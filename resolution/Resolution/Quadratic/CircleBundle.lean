module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Instances.Sign

/-!
# Real vector bundles over the circle

Let `E` be a real vector bundle of rank `r` over the circle `S¹ = ℝ / ℤ`. Its pullback to the
covering `ℝ` is trivial, so `E` is given by an invertible matrix `A` of size `r`, its holonomy. The
total space is the quotient of `ℝ × ℝʳ` by the powers of `(θ, v) ↦ (θ + 1, A v)`, and the sections
are the continuous functions `v : ℝ → ℝʳ` with `v (θ + 1) = A v(θ)`. A map from the bundle of `A` to
the bundle of `B` is a continuous family of matrices `g θ` with `g (θ + 1) * A = B * g θ`. Here, as
in `TwistedBasic.lean`, bundles are described by their holonomies. The files `CircleHolonomy.lean`
and `CircleVectorBundle.lean` compare this description with the vector bundles over the circle in
the sense of Mathlib: every bundle has a holonomy, every invertible matrix is the holonomy of a
bundle, and the isomorphisms and the direct sums of the bundles correspond to those of the matrices.

`HolonomyIso A B` says that the bundles with the holonomies `A` and `B` are isomorphic. As usual in
topological K-theory, isomorphisms are continuous. By `holonomyIso_iff` the bundles are isomorphic
if and only if their ranks are equal and the determinants of `A` and `B` have the same sign. The
sign of the determinant of the holonomy is the first Stiefel–Whitney class of the bundle, an element
of `H¹(S¹; ℤ/2) = {1, -1}`. Here the class is defined in this way, without cohomology (`detSign`).
By `HolonomyIso.exists_smooth` isomorphic bundles are also isomorphic by a smooth family of
matrices, so the classification is the same for smooth bundles. In `TwistedBasic.lean` the
holonomies are orthogonal matrices. For bundles over the circle and for their pullbacks this is no
restriction, because every bundle over the circle is isomorphic to a bundle with an orthogonal
holonomy (`exists_orthogonal_holonomyIso`).

The sign is an invariant because the determinant of `g θ` has a constant sign. Conversely, the
transvections generate the special linear group, so every matrix with positive determinant is joined
to the identity by a smooth path of invertible matrices that is constant near both ends
(`exists_smooth_path_of_det_pos`). Let `γ` be such a path from `1` to `B A⁻¹`. Then
`g θ = B ^ k * γ (θ - k) * A ^ (-k)` for `k ≤ θ < k + 1`, `k ∈ ℤ`, is a smooth isomorphism from the
bundle of `A` to the bundle of `B`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff Matrix MatrixGroups

namespace Resolution

variable {m n o : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype o]
  [DecidableEq o]

/-! ### Isomorphisms -/

/-- The bundles over the circle with the holonomies `A` and `B` are isomorphic: there is a
continuous family of invertible matrices `g θ`, with the inverses `h θ`, such that
`g (θ + 1) * A = B * g θ`. So `v ↦ g v` is a bijection from the functions `v` with
`v (θ + 1) = A v(θ)`, which are the sections of the first bundle, to the sections of the second
bundle. The definition makes sense for all square matrices, but only invertible matrices are
holonomies of bundles. -/
def HolonomyIso (A : Matrix m m ℝ) (B : Matrix n n ℝ) : Prop :=
  ∃ (g : ℝ → Matrix n m ℝ) (h : ℝ → Matrix m n ℝ), Continuous g ∧ Continuous h ∧
    (∀ θ, h θ * g θ = 1) ∧ (∀ θ, g θ * h θ = 1) ∧ ∀ θ, g (θ + 1) * A = B * g θ

namespace HolonomyIso

variable {A : Matrix m m ℝ} {B : Matrix n n ℝ} {C : Matrix o o ℝ}

/-- A change of the basis of `ℝʳ` that does not depend on `θ` is an isomorphism. -/
theorem of_mul_eq {P : Matrix n m ℝ} {Q : Matrix m n ℝ} (hQ : Q * P = 1) (hP : P * Q = 1)
    (h : P * A = B * P) : HolonomyIso A B :=
  ⟨fun _ ↦ P, fun _ ↦ Q, continuous_const, continuous_const, fun _ ↦ hQ, fun _ ↦ hP, fun _ ↦ h⟩

@[refl]
theorem refl (A : Matrix m m ℝ) : HolonomyIso A A :=
  of_mul_eq (one_mul 1) (one_mul 1) (by rw [one_mul, mul_one])

/-- An isomorphism `g` together with its inverse: the inverse matrices `h θ` are an isomorphism in
the other direction. -/
theorem exists_inverse (i : HolonomyIso A B) :
    ∃ (g : ℝ → Matrix n m ℝ) (h : ℝ → Matrix m n ℝ), Continuous g ∧ Continuous h ∧
      (∀ θ, h θ * g θ = 1) ∧ (∀ θ, g θ * h θ = 1) ∧ (∀ θ, g (θ + 1) * A = B * g θ) ∧
        ∀ θ, h (θ + 1) * B = A * h θ := by
  obtain ⟨g, h, cg, ch, hg, gh, eq⟩ := i
  refine ⟨g, h, cg, ch, hg, gh, eq, fun θ ↦ ?_⟩
  calc h (θ + 1) * B = h (θ + 1) * (B * g θ) * h θ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, gh, Matrix.mul_one]
    _ = A * h θ := by rw [← eq, ← Matrix.mul_assoc, hg, Matrix.one_mul]

@[symm]
theorem symm (i : HolonomyIso A B) : HolonomyIso B A :=
  have ⟨g, h, cg, ch, hg, gh, _, eq⟩ := i.exists_inverse
  ⟨h, g, ch, cg, gh, hg, eq⟩

@[trans]
theorem trans (i : HolonomyIso A B) (j : HolonomyIso B C) : HolonomyIso A C := by
  obtain ⟨g, h, cg, ch, hg, gh, eq⟩ := i
  obtain ⟨g', h', cg', ch', hg', gh', eq'⟩ := j
  refine ⟨fun θ ↦ g' θ * g θ, fun θ ↦ h θ * h' θ, cg'.matrix_mul cg, ch.matrix_mul ch',
    fun θ ↦ ?_, fun θ ↦ ?_, fun θ ↦ ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (h' θ), hg', Matrix.one_mul, hg]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (g θ), gh, Matrix.one_mul, gh']
  · rw [Matrix.mul_assoc, eq, ← Matrix.mul_assoc, eq', Matrix.mul_assoc]

/-- The names and the order of the vectors of the basis do not matter. -/
theorem submatrix (B : Matrix n n ℝ) (e : m ≃ n) : HolonomyIso (B.submatrix e e) B := by
  refine of_mul_eq (P := (1 : Matrix n n ℝ).submatrix id e) (Q := (1 : Matrix n n ℝ).submatrix e id)
    ?_ ?_ ?_
  · rw [← Equiv.coe_refl, Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_id_id]
  · rw [Matrix.submatrix_mul_equiv, Matrix.one_mul]
    exact (congrArg (·.submatrix id e) (Matrix.mul_one B)).symm.trans
      (Matrix.submatrix_mul_equiv B 1 id (Equiv.refl n) e).symm

/-- Isomorphic bundles have the same rank. -/
theorem card_eq (i : HolonomyIso A B) : Fintype.card m = Fintype.card n := by
  obtain ⟨g, h, -, -, hg, gh, -⟩ := i
  have := Matrix.trace_mul_comm (h 0) (g 0)
  rw [hg, gh, Matrix.trace_one, Matrix.trace_one] at this
  exact_mod_cast this

end HolonomyIso

/-! ### The sign of the determinant -/

/-- The sign of the determinant of an invertible real matrix, as an element of `ℤˣ = {1, -1}`. The
first Stiefel–Whitney class of a bundle over the circle is defined as this sign for the holonomy of
the bundle. -/
def detSign : GL n ℝ →* ℤˣ :=
  (Units.map ((SignType.castHom (α := ℤ)).comp signHom : ℝ →*₀ ℤ).toMonoidHom).comp
    Matrix.GeneralLinearGroup.det

theorem coe_detSign (A : GL n ℝ) : (detSign A : ℤ) = SignType.sign (A : Matrix n n ℝ).det := rfl

theorem detSign_of_pos {A : GL n ℝ} (h : 0 < (A : Matrix n n ℝ).det) : detSign A = 1 :=
  Units.ext (by rw [coe_detSign, sign_pos h]; rfl)

theorem detSign_of_neg {A : GL n ℝ} (h : (A : Matrix n n ℝ).det < 0) : detSign A = -1 :=
  Units.ext (by rw [coe_detSign, sign_neg h]; rfl)

theorem detSign_eq_one_iff {A : GL n ℝ} : detSign A = 1 ↔ 0 < (A : Matrix n n ℝ).det := by
  refine ⟨fun h ↦ ?_, detSign_of_pos⟩
  by_contra neg
  rw [detSign_of_neg (lt_of_le_of_ne (not_lt.mp neg) A.det_ne_zero)] at h
  exact absurd h (by decide)

/-- Let `M θ` be a continuous family of invertible matrices with `M (θ + 1) * A = B * M θ`. Then the
determinants of `A` and `B` have the same sign, because the determinant of `M θ` has a constant
sign. -/
theorem sign_det_eq_of_bijective {A : Matrix m m ℝ} {B : Matrix n n ℝ} {M : ℝ → Matrix n m ℝ}
    (cM : Continuous M) (bij : ∀ θ, Function.Bijective (M θ).mulVec)
    (eq : ∀ θ, M (θ + 1) * A = B * M θ) : SignType.sign A.det = SignType.sign B.det := by
  obtain ⟨e⟩ : Nonempty (n ≃ m) := Fintype.card_eq.mp <| by
    simpa using (LinearEquiv.ofBijective (M 0).mulVecLin (bij 0)).finrank_eq.symm
  let f (θ : ℝ) : ℝ := ((M θ).submatrix id e).det
  have cf : Continuous f := (cM.matrix_submatrix id e).matrix_det
  have ne (θ : ℝ) : f θ ≠ 0 := by
    refine ((Matrix.isUnit_iff_isUnit_det _).mp <|
      Matrix.mulVec_injective_iff_isUnit.mp fun u v h ↦ ?_).ne_zero
    simp only [Matrix.submatrix_mulVec_equiv, Function.comp_id] at h
    exact e.symm.surjective.injective_comp_right ((bij θ).1 h)
  have rel : f 1 * A.det = B.det * f 0 := by
    have := congrArg (fun N ↦ (N.submatrix id e).det) (eq 0)
    rwa [zero_add, ← Matrix.submatrix_mul_equiv _ _ _ e, Matrix.det_mul,
      Matrix.det_submatrix_equiv_self, ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl n),
      Matrix.det_mul] at this
  have sign : SignType.sign (f 0) = SignType.sign (f 1) :=
    isPreconnected_univ.sign_eq_of_continuousOn cf.continuousOn (fun θ _ ↦ ne θ) trivial trivial
  have := congrArg SignType.sign rel
  rwa [sign_mul, sign_mul, ← sign, mul_comm, mul_left_inj' (by simpa using ne 0)] at this

/-- Isomorphic bundles have the same first Stiefel–Whitney class. -/
theorem HolonomyIso.detSign_eq {A : GL m ℝ} {B : GL n ℝ}
    (i : HolonomyIso (A : Matrix m m ℝ) (B : Matrix n n ℝ)) : detSign A = detSign B := by
  obtain ⟨g, h, cg, -, hg, gh, eq⟩ := i
  refine Units.ext ?_
  rw [coe_detSign, coe_detSign, sign_det_eq_of_bijective cg
    (fun θ ↦ (Matrix.toLin'OfInv (hg θ) (gh θ)).bijective) eq]

/-! ### Paths of invertible matrices -/

/-- The entries of the invertible matrix `γ t` and of its inverse are smooth functions of the real
parameter `t`. -/
private def CircleBundleSmooth (γ : ℝ → GL n ℝ) : Prop :=
  (∀ i j, ContDiff ℝ ∞ fun t ↦ (γ t : Matrix n n ℝ) i j) ∧
    ∀ i j, ContDiff ℝ ∞ fun t ↦ ((γ t)⁻¹ : GL n ℝ) i j

private theorem circleBundle_const (A : GL n ℝ) : CircleBundleSmooth fun _ ↦ A :=
  ⟨fun _ _ ↦ contDiff_const, fun _ _ ↦ contDiff_const⟩

private theorem CircleBundleSmooth.mul {γ δ : ℝ → GL n ℝ} (hγ : CircleBundleSmooth γ)
    (hδ : CircleBundleSmooth δ) : CircleBundleSmooth fun t ↦ γ t * δ t := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · exact ContDiff.sum fun k _ ↦ (hγ.1 i k).mul (hδ.1 k j)
  · simp only [mul_inv_rev]
    exact ContDiff.sum fun k _ ↦ (hδ.2 i k).mul (hγ.2 k j)

private theorem CircleBundleSmooth.comp {γ : ℝ → GL n ℝ} (hγ : CircleBundleSmooth γ) {s : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ s) : CircleBundleSmooth fun t ↦ γ (s t) :=
  ⟨fun i j ↦ (hγ.1 i j).comp hs, fun i j ↦ (hγ.2 i j).comp hs⟩

/-- The matrix `A` is the end of a smooth path of invertible matrices that starts at the identity
and is constant near both ends. -/
private def CircleBundlePath (A : GL n ℝ) : Prop :=
  ∃ γ : ℝ → GL n ℝ, CircleBundleSmooth γ ∧ (∀ t < 1 / 3, γ t = 1) ∧ ∀ t > 2 / 3, γ t = A

private theorem CircleBundlePath.mul {A B : GL n ℝ} (hA : CircleBundlePath A)
    (hB : CircleBundlePath B) : CircleBundlePath (A * B) := by
  obtain ⟨γ, sγ, start, stop⟩ := hA
  obtain ⟨δ, sδ, start', stop'⟩ := hB
  exact ⟨_, sγ.mul sδ, fun t ht ↦ by rw [start t ht, start' t ht, one_mul],
    fun t ht ↦ by rw [stop t ht, stop' t ht]⟩

/-- If the matrices `F c` depend smoothly on `c` and `F 0 = 1`, then `F c` is the end of the path
`F (s t)`, where `s` is a smooth function with `s = 0` for `t < 1 / 3` and `s = c` for
`t > 2 / 3`. -/
private theorem circleBundle_path {F : ℝ → GL n ℝ} (hF : CircleBundleSmooth F) (zero : F 0 = 1)
    (c : ℝ) : CircleBundlePath (F c) := by
  refine ⟨fun t ↦ F (Real.smoothTransition (3 * t - 1) * c),
    hF.comp ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul contDiff_const),
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩ <;> beta_reduce
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero]
  · rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

open Matrix.SpecialLinearGroup in
/-- A transvection `1 + c eᵢⱼ` belongs to the family of the matrices `1 + t eᵢⱼ`. -/
private theorem circleBundle_transvection {i j : n} (hij : i ≠ j) (c : ℝ) :
    CircleBundlePath (toGL (transvection hij c)) := by
  have smooth (k l : n) {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) :
      ContDiff ℝ ∞ fun t ↦ Matrix.transvection i j (s t) k l := by
    refine contDiff_const.add ?_
    simp only [Matrix.single_apply]
    split_ifs
    · exact hs
    · exact contDiff_const
  refine circleBundle_path (F := fun t ↦ toGL (transvection hij t))
    ⟨fun k l ↦ smooth k l contDiff_id, fun k l ↦ ?_⟩ ?_ c
  · simp only [← map_inv, transvection_inv]
    exact smooth k l contDiff_neg
  · rw [transvection_coeff_zero, map_one]

/-- The entries of the product of a transvection and a matrix. -/
private theorem circleBundle_entry (i j : n) (c : ℝ) (M : Matrix n n ℝ) (k l : n) :
    (Matrix.transvection i j c * M) k l = if k = i then M i l + c * M j l else M k l := by
  split_ifs with h
  · rw [h, Matrix.transvection_mul_apply_same]
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ h]

open Matrix.SpecialLinearGroup in
/-- The diagonal matrix with the entries `c` and `c⁻¹` at two places and `1` at the other places is
a product of transvections. -/
private theorem circleBundle_diag {i j : n} (hij : i ≠ j) {c : ℝ} (hc : c ≠ 0) :
    diag2n hij c hc = transvection hij c * (transvection hij.symm (-c⁻¹) * (transvection hij c *
      (transvection hij (-1) * (transvection hij.symm 1 * (transvection hij (-1) * 1))))) := by
  ext k l
  change Matrix.diagonal (fun k ↦ if k = i then c else if k = j then c⁻¹ else 1) k l =
    (Matrix.transvection i j c * (Matrix.transvection j i (-c⁻¹) * (Matrix.transvection i j c *
      (Matrix.transvection i j (-1) * (Matrix.transvection j i 1 * (Matrix.transvection i j (-1) *
        1))))) : Matrix n n ℝ) k l
  simp only [circleBundle_entry, hij, hij.symm, ite_true, ite_false, Matrix.diagonal_apply,
    Matrix.one_apply]
  have hji := hij.symm
  split_ifs <;> grind

open Matrix.SpecialLinearGroup in
/-- The transvections generate the special linear group, so there are paths to all its elements. -/
private theorem circleBundle_special (M : Matrix.SpecialLinearGroup n ℝ) :
    CircleBundlePath (toGL M) := by
  have one : CircleBundlePath (1 : GL n ℝ) := circleBundle_path (circleBundle_const 1) rfl 0
  cases subsingleton_or_nontrivial n
  · rwa [Subsingleton.elim M 1, map_one]
  · refine diagonal_transvection_induction' (fun M ↦ CircleBundlePath (toGL M)) M
      (fun i j hij c hc ↦ ?_) (fun i j hij c ↦ circleBundle_transvection hij c) fun A B hA hB ↦ ?_
    · have t {i j : n} (hij : i ≠ j) (c : ℝ) := circleBundle_transvection hij c
      simp only [circleBundle_diag, map_mul, map_one]
      exact (t _ _).mul <| (t _ _).mul <| (t _ _).mul <| (t _ _).mul <| (t _ _).mul <|
        (t _ _).mul one
    · rw [map_mul]
      exact hA.mul hB

/-- The multiple `eᵗ` of the identity matrix. -/
private def circleBundleScalar (n : Type) [Fintype n] [DecidableEq n] (t : ℝ) : GL n ℝ where
  val := Real.exp t • 1
  inv := Real.exp (-t) • 1
  val_inv := by
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_smul]
  inv_val := by
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      one_smul]

/-- A real matrix with positive determinant is joined to the identity by a smooth path of invertible
matrices that is constant near both ends. -/
theorem exists_smooth_path_of_det_pos {A : GL n ℝ} (hA : 0 < (A : Matrix n n ℝ).det) :
    ∃ γ : ℝ → GL n ℝ, ((∀ i j, ContDiff ℝ ∞ fun t ↦ (γ t : Matrix n n ℝ) i j) ∧
      ∀ i j, ContDiff ℝ ∞ fun t ↦ ((γ t)⁻¹ : GL n ℝ) i j) ∧
        (∀ t < 1 / 3, γ t = 1) ∧ ∀ t > 2 / 3, γ t = A := by
  let c := Real.log (A : Matrix n n ℝ).det / Fintype.card n
  have det : (Real.exp (-c) • (A : Matrix n n ℝ)).det = 1 := by
    cases isEmpty_or_nonempty n
    · exact Matrix.det_isEmpty
    · rw [Matrix.det_smul, ← Real.exp_natCast_mul, mul_neg, mul_div_cancel₀ _ (by simp),
        Real.exp_neg, Real.exp_log hA, inv_mul_cancel₀ hA.ne']
  have scalar : CircleBundlePath (circleBundleScalar n c) :=
    circleBundle_path ⟨fun i j ↦ Real.contDiff_exp.mul contDiff_const,
      fun i j ↦ (Real.contDiff_exp.comp contDiff_neg).mul contDiff_const⟩
      (Units.ext (by simp [circleBundleScalar])) c
  have path := scalar.mul (circleBundle_special ⟨_, det⟩)
  rwa [show circleBundleScalar n c * Matrix.SpecialLinearGroup.toGL ⟨_, det⟩ = A from Units.ext ?_]
    at path
  change (Real.exp c • 1 : Matrix n n ℝ) * Real.exp (-c) • (A : Matrix n n ℝ) = A
  rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    one_smul]

/-- Let `γ` be a smooth family of invertible matrices with `γ t = 1` for `t < 1 / 3` and with
`γ t * A = B` for `t > 2 / 3`. Then the family `B ^ k * γ (θ - k) * A ^ (-k)` for `k ≤ θ < k + 1`,
`k ∈ ℤ`, is smooth. -/
private theorem circleBundle_glue {γ : ℝ → GL n ℝ} (hγ : CircleBundleSmooth γ) {A B : GL n ℝ}
    (start : ∀ t < 1 / 3, γ t = 1) (stop : ∀ t > 2 / 3, γ t * A = B) :
    ∃ g : ℝ → GL n ℝ, CircleBundleSmooth g ∧ ∀ θ, g (θ + 1) * A = B * g θ := by
  let g (θ : ℝ) : GL n ℝ := B ^ ⌊θ⌋ * γ (Int.fract θ) * A ^ (-⌊θ⌋)
  have near (x : ℝ) : g =ᶠ[𝓝 x] fun θ ↦ B ^ ⌊x⌋ * γ (θ - ⌊x⌋) * A ^ (-⌊x⌋) := by
    filter_upwards [Ioo_mem_nhds (show (⌊x⌋ : ℝ) - 1 / 3 < x by linarith [Int.floor_le x])
      (Int.lt_floor_add_one x)] with θ ⟨h₁, h₂⟩
    simp only [g]
    rcases le_or_gt (⌊x⌋ : ℝ) θ with h | h
    · rw [Int.fract, Int.floor_eq_iff.mpr ⟨h, h₂⟩]
    · have fl : ⌊θ⌋ = ⌊x⌋ - 1 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      have eq := stop (Int.fract θ) (by rw [Int.fract, fl]; push_cast; linarith)
      rw [eq_mul_inv_of_mul_eq eq, fl, start _ (by linarith)]
      group
  have smooth (x : ℝ) : CircleBundleSmooth fun θ ↦ B ^ ⌊x⌋ * γ (θ - ⌊x⌋) * A ^ (-⌊x⌋) :=
    ((circleBundle_const _).mul (hγ.comp (contDiff_id.sub contDiff_const))).mul
      (circleBundle_const _)
  refine ⟨g, ⟨fun i j ↦ contDiff_iff_contDiffAt.mpr fun x ↦ ?_,
    fun i j ↦ contDiff_iff_contDiffAt.mpr fun x ↦ ?_⟩, fun θ ↦ ?_⟩
  · exact ((smooth x).1 i j).contDiffAt.congr_of_eventuallyEq
      ((near x).mono fun θ h ↦ by simp only [h])
  · exact ((smooth x).2 i j).contDiffAt.congr_of_eventuallyEq
      ((near x).mono fun θ h ↦ by simp only [h])
  · simp only [g, Int.floor_add_one, Int.fract_add_one]
    group

/-! ### The classification -/

/-- If two bundles have the same rank and the determinants of their holonomies have the same sign,
then there is a smooth isomorphism. -/
private theorem circleBundle_exists_smooth {A : GL m ℝ} {B : GL n ℝ}
    (card : Fintype.card m = Fintype.card n) (sign : detSign A = detSign B) :
    ∃ (g : ℝ → Matrix n m ℝ) (h : ℝ → Matrix m n ℝ),
      (∀ i j, ContDiff ℝ ∞ fun θ ↦ g θ i j) ∧ (∀ i j, ContDiff ℝ ∞ fun θ ↦ h θ i j) ∧
        (∀ θ, h θ * g θ = 1) ∧ (∀ θ, g θ * h θ = 1) ∧
          ∀ θ, g (θ + 1) * (A : Matrix m m ℝ) = (B : Matrix n n ℝ) * g θ := by
  obtain ⟨e⟩ : Nonempty (m ≃ n) := Fintype.card_eq.mp card
  let A' : GL n ℝ := Matrix.GeneralLinearGroup.reindex ℝ e A
  have iso : HolonomyIso (A' : Matrix n n ℝ) (A : Matrix m m ℝ) := .submatrix _ e.symm
  obtain ⟨γ, sγ, start, stop⟩ := exists_smooth_path_of_det_pos (A := B * A'⁻¹) <|
    detSign_eq_one_iff.mp (by rw [map_mul, map_inv, iso.detSign_eq, sign, mul_inv_cancel])
  obtain ⟨g, sg, eq⟩ := circleBundle_glue (A := A') (B := B) sγ start
    fun t ht ↦ by rw [stop t ht, inv_mul_cancel_right]
  refine ⟨fun θ ↦ (g θ : Matrix n n ℝ).submatrix id e,
    fun θ ↦ ((g θ)⁻¹ : GL n ℝ).val.submatrix e id, fun i j ↦ sg.1 i (e j), fun i j ↦ sg.2 (e i) j,
    fun θ ↦ ?_, fun θ ↦ ?_, fun θ ↦ ?_⟩
  · rw [← Equiv.coe_refl, Matrix.submatrix_mul_equiv, Units.inv_mul, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Units.mul_inv, Matrix.submatrix_id_id]
  · calc (g (θ + 1) : Matrix n n ℝ).submatrix id e * (A : Matrix m m ℝ)
        = (g (θ + 1) : Matrix n n ℝ).submatrix id e * (A' : Matrix n n ℝ).submatrix e e := by
          congr 1
          ext i j
          simp [A']
      _ = ((g (θ + 1) * A' : GL n ℝ) : Matrix n n ℝ).submatrix id e :=
          Matrix.submatrix_mul_equiv _ _ id e e
      _ = ((B * g θ : GL n ℝ) : Matrix n n ℝ).submatrix id e := by rw [eq]
      _ = (B : Matrix n n ℝ) * (g θ : Matrix n n ℝ).submatrix id e :=
          (Matrix.submatrix_mul_equiv _ _ id (.refl n) e).symm

/-- **The classification of the real vector bundles over the circle.** Two bundles are isomorphic if
and only if they have the same rank and the determinants of their holonomies have the same sign. -/
theorem holonomyIso_iff {A : GL m ℝ} {B : GL n ℝ} :
    HolonomyIso (A : Matrix m m ℝ) (B : Matrix n n ℝ) ↔
      Fintype.card m = Fintype.card n ∧ detSign A = detSign B := by
  refine ⟨fun i ↦ ⟨i.card_eq, i.detSign_eq⟩, fun ⟨card, sign⟩ ↦ ?_⟩
  obtain ⟨g, h, sg, sh, eq⟩ := circleBundle_exists_smooth card sign
  exact ⟨g, h, continuous_matrix fun i j ↦ (sg i j).continuous,
    continuous_matrix fun i j ↦ (sh i j).continuous, eq⟩

/-- Every bundle is isomorphic to a bundle with an orthogonal holonomy, for example the identity
matrix or a reflection. -/
theorem exists_orthogonal_holonomyIso (A : GL n ℝ) :
    ∃ O : GL n ℝ, (O : Matrix n n ℝ) * (O : Matrix n n ℝ)ᵀ = 1 ∧
      HolonomyIso (A : Matrix n n ℝ) (O : Matrix n n ℝ) := by
  by_cases h : 0 < (A : Matrix n n ℝ).det
  · exact ⟨1, by simp, holonomyIso_iff.mpr ⟨rfl, by rw [detSign_of_pos h, map_one]⟩⟩
  have neg : (A : Matrix n n ℝ).det < 0 := lt_of_le_of_ne (not_lt.mp h) A.det_ne_zero
  obtain ⟨i⟩ : Nonempty n := by
    by_contra! empty
    exact h (by rw [Matrix.det_isEmpty]; exact one_pos)
  let D : Matrix n n ℝ := Matrix.diagonal (Function.update 1 i (-1))
  have square : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  have det : D.det = -1 := by
    rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
    simp
  refine ⟨⟨D, D, square, square⟩, ?_, holonomyIso_iff.mpr ⟨rfl, ?_⟩⟩
  · change D * Dᵀ = 1
    rw [Matrix.diagonal_transpose, square]
  · rw [detSign_of_neg neg, detSign_of_neg (A := ⟨D, D, square, square⟩)]
    change D.det < 0
    rw [det]
    norm_num

/-- Bundles that are isomorphic by a continuous family of matrices are isomorphic by a smooth
family. -/
theorem HolonomyIso.exists_smooth {A : GL m ℝ} {B : GL n ℝ}
    (i : HolonomyIso (A : Matrix m m ℝ) (B : Matrix n n ℝ)) :
    ∃ (g : ℝ → Matrix n m ℝ) (h : ℝ → Matrix m n ℝ),
      (∀ i j, ContDiff ℝ ∞ fun θ ↦ g θ i j) ∧ (∀ i j, ContDiff ℝ ∞ fun θ ↦ h θ i j) ∧
        (∀ θ, h θ * g θ = 1) ∧ (∀ θ, g θ * h θ = 1) ∧
          ∀ θ, g (θ + 1) * (A : Matrix m m ℝ) = (B : Matrix n n ℝ) * g θ :=
  circleBundle_exists_smooth i.card_eq i.detSign_eq

end Resolution
