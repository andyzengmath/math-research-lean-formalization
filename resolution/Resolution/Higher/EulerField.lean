module

public import Resolution.Higher.Comparison
public import Resolution.Higher.EulerOperator
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# The total Euler field of a homogeneous complex

Let `F` be a finite complex of free modules over the polynomials in the normal variables `y_j`, and
let the elements `e_a` of the frames have integer weights `w_a`. The functions on the graded bundle
with the sections `F₁, F₂, …` are the multilinear cochains with values in the polynomials. Let `ξ^a`
be the coordinates of the fibres that are dual to the frame. The total Euler field of Section 8 of
the paper is

`Ẽ = ∑ y_j ∂_{y_j} - ∑ w_a ξ^a ∂_{ξ^a}`.

* `FreeComplex.totalEulerField_nary` is this formula in terms of the coefficients of a function.
  In particular `Ẽ` is the Euler field on the functions of the base
  (`FreeComplex.totalEulerField_constCochain`), and it multiplies the coordinate `ξ^a` by `-w_a`
  (`FreeComplex.totalEulerField_fibreCoordinate`). It is a derivation (`totalEulerField_cup`).
* `FreeComplex.hasWeight_iff_totalEulerField`: an operation has the weight `v` if and only if the
  commutator of `Ẽ` with its vector field is `v` times this vector field.
* `FreeComplex.IsAlgebroid.hasWeight_iff_commute`: let the matrices of `F` be homogeneous, and let
  the derivations of the anchor have the weights of the frame of `F₀`. Then all brackets of a
  structure of an `L∞`-algebroid have weight zero if and only if `[Ẽ, Q] = 0`, where `Q` is the
  homological vector field of the structure.

For the resolutions of a module of vector fields on a tube these statements are
`GradedComplex.hasWeight_iff_commute` and, for the comparison morphisms,
`GradedComplex.isWeightZero_iff_totalEulerField`. The versions for functions and operations with
smooth coefficients are in `Resolution/Higher/SmoothEulerField.lean`.
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym TopologicalSpace

namespace Resolution

/-! ### Complexes of free modules over a polynomial ring -/

section Polynomials

variable {k S : Type} [CommRing k] [CommRing S] [Algebra k S] {c : ℕ}

/-- The Euler operator for the degrees of polynomials is the Euler field `∑ y_j ∂_{y_j}`. -/
theorem eulerOperator_polyPiece (P : MvPolynomial (Fin c) S) :
    eulerOperator (polyPiece k S c) P =
      ∑ j, MvPolynomial.X j * MvPolynomial.pderiv j P := by
  induction P using Decomposition.inductionOn (polyPiece k S c) with
  | zero => simp
  | add P Q hP hQ => simp only [map_add, mul_add, Finset.sum_add_distrib, hP, hQ]
  | @homogeneous d P =>
    rw [eulerOperator_of_mem P.2]
    obtain ⟨P, hP⟩ := P
    rcases lt_or_ge d 0 with hd | hd
    · obtain rfl : P = 0 := MvPolynomial.ext _ _ fun l ↦ by
        by_contra hl
        have := hP l (by simpa using hl)
        omega
      simp
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd
      have hom : MvPolynomial.IsHomogeneous P n := fun l hl ↦ by
        change Finsupp.weight (fun _ ↦ 1) l = n
        rw [← Finsupp.degree_eq_weight_one]
        exact_mod_cast hP l hl
      rw [hom.sum_X_mul_pderiv, natCast_zsmul]

namespace FreeComplex

variable {F : FreeComplex (MvPolynomial (Fin c) S)} {w : ∀ i, Fin (F.rank i) → ℤ}

/-- The Euler operator for the weights of a complex acts on the coefficients of an element by the
Euler field, and it multiplies the elements of the frame by their weights. -/
theorem eulerOperator_weightPart_apply (x : F.Total) (i : ℕ) (b : Fin (F.rank (i + 1))) :
    eulerOperator (F.weightPart w k) x i b =
      ∑ j, MvPolynomial.X j * MvPolynomial.pderiv j (x i b) + w (i + 1) b • x i b := by
  rw [← eulerOperator_polyPiece (k := k)]
  induction x using Decomposition.inductionOn (F.weightPart w k) with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, hx, hy, map_add, smul_add]
    abel
  | @homogeneous D x =>
    have hx : (x : F.Total) i b ∈ polyPiece k S c (D - w (i + 1) b) :=
      mem_vecPiece.1 (x.2 i trivial) b
    rw [eulerOperator_of_mem x.2, eulerOperator_of_mem hx, ← add_smul, sub_add_cancel]
    rfl

/-- **The total Euler field** `Ẽ = ∑ y_j ∂_{y_j} - ∑ w_a ξ^a ∂_{ξ^a}` of a complex with weights. It
acts on the functions of the graded bundle, the multilinear cochains with values in the polynomials;
the operator is defined on all linear maps. Here `ξ^a` are the coordinates of the fibres that are
dual to the frame, and `w_a` are the weights of the frame (`FreeComplex.totalEulerField_nary`). -/
abbrev totalEulerField (F : FreeComplex (MvPolynomial (Fin c) S)) (w : ∀ i, Fin (F.rank i) → ℤ)
    (k : Type) [CommRing k] [Algebra k S] :
    (GSym (F.gradedModule k).gr →ₗ[k] MvPolynomial (Fin c) S) →ₗ[k]
      GSym (F.gradedModule k).gr →ₗ[k] MvPolynomial (Fin c) S :=
  Resolution.totalEulerField (F.gradedModule k).gr (F.weightPart w k) (polyPiece k S c)

/-- **The total Euler field in coordinates**, the formula `Ẽ = ∑ y_j ∂_{y_j} - ∑ w_a ξ^a ∂_{ξ^a}` of
Section 8 of the paper. A multilinear function `φ` is a sum of terms `f ξ^{b₁} ⋯ ξ^{bₙ}`, where the
coefficients `f` are given by its values on the elements of the frame. The coefficients of `Ẽ φ` are
`∑ y_j ∂_{y_j} f - (w_{b₁} + ⋯ + w_{bₙ}) f`. -/
theorem totalEulerField_nary (φ : GSym (F.gradedModule k).gr →ₗ[k] MvPolynomial (Fin c) S) {n : ℕ}
    (x : Fin n → Σ i, Fin (F.rank (i + 1))) :
    nary (F.gradedModule k).gr (F.totalEulerField w k φ) (fun j ↦ F.frameElement (x j)) =
      ∑ j, MvPolynomial.X j *
          MvPolynomial.pderiv j (nary (F.gradedModule k).gr φ fun j ↦ F.frameElement (x j)) -
        (∑ j, w ((x j).1 + 1) (x j).2) •
          nary (F.gradedModule k).gr φ fun j ↦ F.frameElement (x j) := by
  rw [← eulerOperator_polyPiece (k := k), nary, nary, linearField_apply,
    der_eulerOperator (F.compatible_weightPart w) (prod_frameElement_mem_wordWeight x), map_zsmul]

/-- On the functions of the base the total Euler field is the Euler field `∑ y_j ∂_{y_j}`. In
particular it maps every normal coordinate to itself, and it vanishes on the functions of the
parameters. -/
theorem totalEulerField_constCochain (P : MvPolynomial (Fin c) S) :
    F.totalEulerField w k (constCochain (F.gradedModule k).gr P) =
      constCochain (F.gradedModule k).gr
        (∑ j, MvPolynomial.X j * MvPolynomial.pderiv j P) := by
  rw [linearField_constCochain, eulerOperator_polyPiece]

/-- The coordinate `ξ^a` of the fibres that is dual to the element `a` of the frame. It is the
function that sends a section to its coefficient of this element. -/
def fibreCoordinate (F : FreeComplex (MvPolynomial (Fin c) S)) (k : Type) [CommRing k] [Algebra k S]
    (a : Σ i, Fin (F.rank (i + 1))) :
    GSym (F.gradedModule k).gr →ₗ[k] MvPolynomial (Fin c) S :=
  (LinearMap.proj (φ := fun _ ↦ MvPolynomial (Fin c) S) a.2 ∘ₗ
    LinearMap.proj (φ := fun i ↦ Fin (F.rank (i + 1)) → MvPolynomial (Fin c) S) a.1) ∘ₗ
      letter (F.gradedModule k).gr

/-- The coordinate that is dual to an element of the frame of `Fᵢ₊₁` is a multilinear function of
degree `i + 1`. -/
theorem isLin_fibreCoordinate (a : Σ i, Fin (F.rank (i + 1))) :
    IsHomog (gr (F.gradedModule k).gr) (Cdga.ofComm k (MvPolynomial (Fin c) S)).gr (a.1 + 1)
        (F.fibreCoordinate k a) ∧
      IsLin (F.gradedModule k) (a.1 + 1) (F.fibreCoordinate k a) := by
  refine ⟨fun n b hb ↦ Cdga.mem_ofComm_gr.2 ?_, fun n P hP x b ↦ ?_⟩
  · have mem : letter (F.gradedModule k).gr b ∈ (F.gradedModule k).gr n := by
      have := isHomog_letter n b hb
      rwa [add_zero] at this
    by_cases h : n = -(a.1 + 1)
    · exact .inl (by omega)
    · exact .inr (congrFun (mem a.1 h) a.2)
  · change letter (F.gradedModule k).gr (ι _ (P • x) * b) a.1 a.2 =
      ((a.1 + 1) * n).negOnePow • P • letter (F.gradedModule k).gr (ι _ x * b) a.1 a.2
    rw [letter_ι_mul, letter_ι_mul, smul_comm]
    rcases Cdga.mem_ofComm_gr.1 hP with rfl | rfl
    · rw [mul_zero, Int.negOnePow_zero, one_smul]
      rfl
    · rw [zero_smul, zero_smul, smul_zero]
      rfl

/-- The total Euler field multiplies the coordinate `ξ^a` by its weight `-w_a`. -/
theorem totalEulerField_fibreCoordinate (a : Σ i, Fin (F.rank (i + 1))) :
    F.totalEulerField w k (F.fibreCoordinate k a) = -(w (a.1 + 1) a.2 • F.fibreCoordinate k a) := by
  rw [fibreCoordinate, linearField_comp_letter]
  refine LinearMap.ext fun c ↦ ?_
  change eulerOperator (polyPiece k S _) (letter _ c a.1 a.2) -
    eulerOperator (F.weightPart w k) (letter _ c) a.1 a.2 = -(w (a.1 + 1) a.2 • letter _ c a.1 a.2)
  rw [eulerOperator_weightPart_apply, eulerOperator_polyPiece, sub_add_cancel_left]

/-- The degrees of the coefficients are compatible with the trivial grading of the polynomials by
the cohomological degree. -/
private theorem eulerField_compatible_ofComm :
    Compatible (Cdga.ofComm k (MvPolynomial (Fin c) S)).gr (polyPiece k S c) := fun i P hP d ↦ by
  rcases Cdga.mem_ofComm_gr.1 hP with rfl | rfl
  · exact Cdga.mem_ofComm_gr.2 (.inl rfl)
  · rw [decompose_zero]; exact zero_mem _

/-- The total Euler field maps homogeneous multilinear functions of degree `n` to such
functions. -/
theorem isLin_totalEulerField {n : ℤ}
    {φ : GSym (F.gradedModule k).gr →ₗ[k] MvPolynomial (Fin c) S}
    (hφ : IsHomog (gr (F.gradedModule k).gr) (Cdga.ofComm k (MvPolynomial (Fin c) S)).gr n φ)
    (hφ' : IsLin (F.gradedModule k) n φ) :
    IsHomog (gr (F.gradedModule k).gr) (Cdga.ofComm k (MvPolynomial (Fin c) S)).gr n
        (F.totalEulerField w k φ) ∧
      IsLin (F.gradedModule k) n (F.totalEulerField w k φ) :=
  ⟨isHomog_totalEulerField (F.compatible_weightPart w) eulerField_compatible_ofComm hφ,
    Resolution.isLin_totalEulerField (F.isWeightedModule_weightPart w) eulerField_compatible_ofComm
      mul_mem_polyPiece hφ'⟩

section Structures

variable {D : Fin (F.rank 0) → Derivation k (MvPolynomial (Fin c) S) (MvPolynomial (Fin c) S)}
  {s : LInfAlgebroid (F.gradedModule k)}

/-- The anchor of a structure on a complex with homogeneous matrices has weight zero. -/
theorem IsAlgebroid.hasWeight_Q (hs : F.IsAlgebroid D s)
    (hF : ∀ i, Homogeneous (w i) (w (i + 1)) (F.d i)) (hD : IsWeightedFrame (w 0) D) {d : ℤ}
    {P : MvPolynomial (Fin c) S} (hP : P ∈ polyPiece k S c d) :
    HasWeight (F.gradedModule k).gr (F.weightPart w k) (polyPiece k S c) d (s.Q P) :=
  fun e b hb ↦ by
    rw [(F.strictAnchor s.toPreLInfAlgebroid).Q_apply, hs.Q_ι,
      show (Cdga.ofComm k (MvPolynomial (Fin c) S)).d P = 0 from rfl, smul_zero, zero_add, add_comm]
    exact anchor_apply_mem hF hD (letter_mem_of_mem_wordWeight hb) hP

/-- **Weights of operations and the total Euler field.** Let the ground ring contain `ℚ`.
Composition with the coderivation of an operation `f` is, up to a sign, the vertical vector field
with the components `f` on the graded bundle. The operation has the weight `v` if and only if the
commutator of the total Euler field with this vector field is `v` times the vector field. -/
theorem hasWeight_iff_totalEulerField [Algebra ℚ k] {m v : ℤ}
    {f : GSym (F.gradedModule k).gr →ₗ[k] F.Total}
    (hf : IsHomog (gr (F.gradedModule k).gr) (F.gradedModule k).gr m f) :
    HasWeight (F.gradedModule k).gr (F.weightPart w k) (F.weightPart w k) v f ↔
      ∀ (n : ℤ) (φ : GSym (F.gradedModule k).gr →ₗ[k] MvPolynomial (Fin c) S),
        IsHomog (gr (F.gradedModule k).gr) (Cdga.ofComm k (MvPolynomial (Fin c) S)).gr n φ →
        IsLin (F.gradedModule k) n φ →
        F.totalEulerField w k (φ ∘ₗ GSym.coder f) - F.totalEulerField w k φ ∘ₗ GSym.coder f =
          v • (φ ∘ₗ GSym.coder f) := by
  obtain ⟨𝓑, -⟩ := exists_dualBasis_of_projective (F.gradedModule k) (b := -1)
    fun i hi ↦ F.degreePart_eq_bot_of_nonneg k (by lia)
  exact hasWeight_iff_totalEulerField_comp_coder (F.compatible_weightPart w) 𝓑 hf

/-- **A structure has weight zero if and only if `[Ẽ, Q] = 0`.** Let the ground ring contain `ℚ`,
let the matrices of `F` be homogeneous, and let the derivations of the anchor commute, be linearly
independent and have the weights of the frame of `F₀` (`IsWeightedFrame`). Let `s` be a structure of
an `L∞`-algebroid on `F` with the given differential and anchor. All brackets of `s` have weight
zero if and only if the total Euler field commutes with the homological vector field of `s`, which
is the Chevalley–Eilenberg differential of the functions on the graded bundle. -/
theorem IsAlgebroid.hasWeight_iff_commute [Algebra ℚ k] (hs : F.IsAlgebroid D s)
    (hF : ∀ i, Homogeneous (w i) (w (i + 1)) (F.d i)) (hD : IsWeightedFrame (w 0) D) :
    HasWeight (F.gradedModule k).gr (F.weightPart w k) (F.weightPart w k) 0 s.q ↔
      ∀ (n : ℤ) (φ : GSym (F.gradedModule k).gr →ₗ[k] MvPolynomial (Fin c) S),
        IsHomog (gr (F.gradedModule k).gr) (Cdga.ofComm k (MvPolynomial (Fin c) S)).gr n φ →
        IsLin (F.gradedModule k) n φ →
        F.totalEulerField w k (s.ceD n φ) = s.ceD n (F.totalEulerField w k φ) := by
  obtain ⟨𝓑, -⟩ := exists_dualBasis_of_projective (F.gradedModule k) (b := -1)
    fun i hi ↦ F.degreePart_eq_bot_of_nonneg k (by lia)
  exact ((commute_totalEulerField_ceD_iff (𝒜 := polyPiece k S c) (F.compatible_weightPart w) 𝓑
    s.toPreLInfAlgebroid).trans (and_iff_left fun d P hP ↦ hs.hasWeight_Q hF hD hP)).symm

end Structures

end FreeComplex

end Polynomials

/-! ### Resolutions of modules of vector fields -/

namespace GradedComplex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {c e : ℕ}
  {β : Module.Basis (Fin e) ℝ E} {K K' : GradedComplex V c} {e₀ : Fin (e + c) ≃ Fin (K.rank 0)}
  {S : LInfAlgebroid (K.free.gradedModule ℝ)} {S' : LInfAlgebroid (K'.free.gradedModule ℝ)}

/-- **Structures of weight zero and the total Euler field.** Let the frame of the term `F₀` of the
graded complex `K` be identified with the constant frame of the vector fields on the tube, with its
weights. Let `S` be a structure of an `L∞`-algebroid on the terms `F₁, F₂, …` of `K` with the
differential and the anchor of `K`. All brackets of `S` have weight zero if and only if the
homological vector field of `S`, its Chevalley–Eilenberg differential, commutes with the total Euler
field. -/
theorem hasWeight_iff_commute (weight : ∀ a, K.weight 0 (e₀ a) = frameWeight e c a)
    (hS : K.free.IsAlgebroid (polyFrame V c β ∘ e₀.symm) S) :
    HasWeight (K.free.gradedModule ℝ).gr (K.free.weightPart K.weight ℝ)
        (K.free.weightPart K.weight ℝ) 0 S.q ↔
      ∀ (n : ℤ) (φ : GSym (K.free.gradedModule ℝ).gr →ₗ[ℝ] Poly V c),
        IsHomog (gr (K.free.gradedModule ℝ).gr) (Cdga.ofComm ℝ (Poly V c)).gr n φ →
        IsLin (K.free.gradedModule ℝ) n φ →
        K.free.totalEulerField K.weight ℝ (S.ceD n φ) =
          S.ceD n (K.free.totalEulerField K.weight ℝ φ) :=
  FreeComplex.IsAlgebroid.hasWeight_iff_commute (F := K.free) (w := K.weight) hS K.homogeneous
    ((isWeightedFrame_polyFrame β).comp_symm e₀ weight)

/-- **Comparison morphisms of weight zero and the total Euler fields.** An `L∞`-morphism between
structures on two graded complexes has weight zero if and only if the pullback of functions along
the morphism intertwines the total Euler fields of the two graded bundles. -/
theorem isWeightZero_iff_totalEulerField
    (Φ : LInfHom S.toPreLInfAlgebroid S'.toPreLInfAlgebroid) :
    IsWeightZero Φ ↔
      ∀ (n : ℤ) (φ : GSym (K'.free.gradedModule ℝ).gr →ₗ[ℝ] Poly V c),
        IsHomog (gr (K'.free.gradedModule ℝ).gr) (Cdga.ofComm ℝ (Poly V c)).gr n φ →
        IsLin (K'.free.gradedModule ℝ) n φ →
        K.free.totalEulerField K.weight ℝ (φ ∘ₗ GSym.expo Φ.F) =
          K'.free.totalEulerField K'.weight ℝ φ ∘ₗ GSym.expo Φ.F := by
  obtain ⟨𝓑, -⟩ := exists_dualBasis_of_projective (K'.free.gradedModule ℝ) (b := -1)
    fun i hi ↦ K'.free.degreePart_eq_bot_of_nonneg ℝ (by lia)
  exact hasWeight_zero_iff_totalEulerField_comp_expo (𝒜 := polyPiece ℝ (smoothOn V) c)
    (K.free.compatible_weightPart K.weight) 𝓑 Φ.isHomog_F Φ.F_one

end GradedComplex

end Resolution
