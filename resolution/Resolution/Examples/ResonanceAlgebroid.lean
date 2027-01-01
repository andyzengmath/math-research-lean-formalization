module

public import Resolution.Examples.Resonance
public import Resolution.Quadratic.Algebroid
public import Resolution.Quadratic.Calculus
import Resolution.Quadratic.Restriction

/-!
# The dg Lie algebroid of the resonance example

The resolution `0 → 𝓐 ε → 𝓐³ → 𝓕 → 0` of the module of the fields `x Z₁`, `y Z₁`, `(x² + y²) Z₂` has
exactly one structure of a strict dg Lie algebroid with `d ε = -y e₁ + x e₂`,
`[e₁, e₂] = x e₁ + y e₂` and `[eᵢ, e₃] = [eᵢ, ε] = 0` (Example 3.6 of the paper). The structure only
uses that `Z₁` and `Z₂` are commuting derivations with `Z₁ x = -y`, `Z₁ y = x`, `Z₂ x = Z₂ y = 0`,
so it is first constructed over an arbitrary commutative ring with these data. Its differential and
its bracket have weight zero, if `e₁`, `e₂`, `e₃` and `ε` have the weights `1`, `1`, `2` and `2`.
For a function `η` of the parameter, the operator `h` with `h e₃ = -η ε` is a derivation of the
bracket, and `d h + h d` is the derivation with `e₃ ↦ η (y e₁ - x e₂)`. Its matrix is the transpose
of the resonance `N` of the example.
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial Topology TopologicalSpace
open scoped ContDiff

namespace Resolution

/-- Two commuting derivations `Z₁` (`rotation`) and `Z₂` (`transverse`) of a ring and two elements
`x`, `y` of the ring with `Z₁ x = -y`, `Z₁ y = x` and `Z₂ x = Z₂ y = 0`. -/
structure ResonanceData (𝕜 R : Type) [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R] where
  /-- The first coordinate. -/
  x : R
  /-- The second coordinate. -/
  y : R
  /-- The derivation `Z₁`, which acts on `x` and `y` like the rotation of the plane. -/
  rotation : Derivation 𝕜 R R
  /-- The derivation `Z₂`, which annihilates `x` and `y`. -/
  transverse : Derivation 𝕜 R R
  comm : ⁅rotation, transverse⁆ = 0
  rotation_x : rotation x = -y
  rotation_y : rotation y = x
  transverse_x : transverse x = 0
  transverse_y : transverse y = 0

/-- The grading of `R³ × R`: the factor `R³` has degree zero and the factor `R` has
degree `-1`. -/
def resonancePart (R : Type) [CommRing R] : ℕ → Submodule R ((Fin 3 → R) × R)
  | 0 => LinearMap.range (LinearMap.inl R (Fin 3 → R) R)
  | 1 => LinearMap.range (LinearMap.inr R (Fin 3 → R) R)
  | _ + 2 => ⊥

/-- An element of degree zero has no component in the second factor. -/
private theorem resonanceAlgebroid_snd {R : Type} [CommRing R] {a : (Fin 3 → R) × R}
    (h : a ∈ resonancePart R 0) : a.2 = 0 := by
  obtain ⟨u, rfl⟩ := h
  rfl

/-- An element of negative degree has no component in the first factor. -/
private theorem resonanceAlgebroid_fst {R : Type} [CommRing R] {i : ℕ} {a : (Fin 3 → R) × R}
    (h : a ∈ resonancePart R (i + 1)) : a.1 = 0 := by
  match i, h with
  | 0, h =>
    obtain ⟨u, rfl⟩ := h
    rfl
  | i + 1, h => exact congrArg Prod.fst (show a = 0 from h)

theorem isInternal_resonancePart (R : Type) [CommRing R] :
    DirectSum.IsInternal (resonancePart R) := by
  have h : IsCompl (resonancePart R 0) (resonancePart R 1) := LinearMap.isCompl_range_inl_inr
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i ↦ ?_)
    (top_unique (h.sup_eq_top.ge.trans (sup_le (le_iSup _ 0) (le_iSup _ 1))))
  match i with
  | 0 =>
    refine h.disjoint.mono_right (iSup₂_le fun j hj ↦ ?_)
    match j with
    | 0 => exact absurd rfl hj
    | 1 => exact le_rfl
    | j + 2 => exact bot_le
  | 1 =>
    refine h.disjoint.symm.mono_right (iSup₂_le fun j hj ↦ ?_)
    match j with
    | 0 => exact le_rfl
    | 1 => exact absurd rfl hj
    | j + 2 => exact bot_le
  | i + 2 => exact disjoint_bot_left

/-- The conditions of Example 3.6 on a strict dg Lie algebroid with the module `R³ × R`, for two
elements `x` and `y` of the ring `R` and three derivations `Y₁`, `Y₂`, `Y₃`. The standard basis of
`R³` is `e₁`, `e₂`, `e₃`, and `ε` is the generator of the factor `R`. The other brackets of the
members of the frame are zero: `[ε, ε]` has the degree `-2`, and `[eᵢ, eᵢ] = 0` by the skew
symmetry, if two is invertible. So these conditions determine the structure (`IsResonanceModel.eq`).
-/
structure IsResonanceModel {𝕜 R : Type} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R] (x y : R)
    (Y : Fin 3 → Derivation 𝕜 R R) (L : StrictDGLieAlgebroid 𝕜 R ((Fin 3 → R) × R)) : Prop where
  /-- The factor `R³` has degree zero and the factor `R` has degree `-1`. -/
  part_eq : L.part = resonancePart R
  /-- The anchor maps `eᵢ` to `Yᵢ`. -/
  anchor_eq : ∀ i, L.anchor (Pi.single i 1, 0) = Y i
  /-- `d ε = -y e₁ + x e₂`. -/
  d_eq : L.d (0, 1) = (![-y, x, 0], 0)
  /-- `[e₁, e₂] = x e₁ + y e₂`. -/
  bracket_eq : L.bracket (Pi.single 0 1, 0) (Pi.single 1 1, 0) = (![x, y, 0], 0)
  /-- `[eᵢ, e₃] = 0`. -/
  bracket_third : ∀ i, L.bracket (Pi.single i 1, 0) (Pi.single 2 1, 0) = 0
  /-- `[eᵢ, ε] = 0`. -/
  bracket_last : ∀ i, L.bracket (Pi.single i 1, 0) (0, 1) = 0

/-- The conditions of Example 3.6 determine the strict dg Lie algebroid, if two is invertible. By
the Leibniz rule and the skew symmetry, the brackets of the members of the frame determine all
brackets. -/
theorem IsResonanceModel.eq {𝕜 R : Type} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R] {x y : R}
    {Y : Fin 3 → Derivation 𝕜 R R} {L L' : StrictDGLieAlgebroid 𝕜 R ((Fin 3 → R) × R)}
    (h : IsResonanceModel x y Y L) (h' : IsResonanceModel x y Y L') (two : IsUnit (2 : R)) :
    L = L' := by
  let e (i : Fin 3) : (Fin 3 → R) × R := (Pi.single i 1, 0)
  let G : ℕ → Set ((Fin 3 → R) × R)
    | 0 => Set.range e
    | 1 => {(0, 1)}
    | _ + 2 => ∅
  have part : L.part = L'.part := h.part_eq.trans h'.part_eq.symm
  have e_mem (i) : e i ∈ L.part 0 := h.part_eq ▸ ⟨_, rfl⟩
  have ε_mem : ((0, 1) : (Fin 3 → R) × R) ∈ L.part 1 := h.part_eq ▸ ⟨1, rfl⟩
  -- the brackets of the members of the frame of degree zero
  have symm {a b} (ha : a ∈ L.part 0) (hb : b ∈ L.part 0)
      (eq : L.bracket a b = L'.bracket a b) : L.bracket b a = L'.bracket b a := by
    rw [L.skew ha hb, L'.skew (part ▸ ha) (part ▸ hb), eq]
  have self {L : StrictDGLieAlgebroid 𝕜 R ((Fin 3 → R) × R)} {a} (ha : a ∈ L.part 0) :
      L.bracket a a = 0 := by
    have := L.skew ha ha
    rw [mul_zero, pow_zero, one_smul, eq_neg_iff_add_eq_zero, ← two_smul R] at this
    exact two.smul_eq_zero.mp this
  have first : L.bracket (e 0) (e 1) = L'.bracket (e 0) (e 1) :=
    h.bracket_eq.trans h'.bracket_eq.symm
  have third (i) : L.bracket (e i) (e 2) = L'.bracket (e i) (e 2) :=
    (h.bracket_third i).trans (h'.bracket_third i).symm
  have frame (i j) : L.bracket (e i) (e j) = L'.bracket (e i) (e j) := by
    have diag (i) : L.bracket (e i) (e i) = L'.bracket (e i) (e i) :=
      (self (e_mem i)).trans (self (part ▸ e_mem i)).symm
    fin_cases i <;> fin_cases j
    exacts [diag 0, first, third 0, symm (e_mem 0) (e_mem 1) first, diag 1, third 1,
      symm (e_mem 0) (e_mem 2) (third 0), symm (e_mem 1) (e_mem 2) (third 1), diag 2]
  have last (i) : L.bracket (e i) (0, 1) = L'.bracket (e i) (0, 1) :=
    (h.bracket_last i).trans (h'.bracket_last i).symm
  refine StrictDGLieAlgebroid.ext_of_generators part (G := G) (Θ := fun _ ↦ {1}) (fun i ↦ ?_)
    (fun i a b eq ↦ by simpa using eq 1 rfl) (fun a b eq ↦ by simpa using eq 1 rfl) ?_ ?_ ?_ ?_
  · match i with
    | 0 => exact Set.range_subset_iff.mpr e_mem
    | 1 => exact Set.singleton_subset_iff.mpr ε_mem
    | i + 2 => exact Set.empty_subset _
  · rintro i a ha θ rfl
    rw [one_smul]
    rw [h.part_eq] at ha
    match i, ha with
    | 0, ⟨u, hu⟩ =>
      have : a = ∑ i, u i • e i := by
        rw [← hu]
        refine Prod.ext ?_ ?_
        · simpa [e, Prod.fst_sum] using pi_eq_sum_univ' u
        · simp [e, Prod.snd_sum]
      exact this ▸ sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    | 1, ⟨r, hr⟩ =>
      have : a = r • ((0, 1) : (Fin 3 → R) × R) := by simp [← hr]
      exact this ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    | i + 2, ha => exact (show a = 0 from ha) ▸ zero_mem _
  · intro i a ha
    match i, ha with
    | 0, ha => exact (Set.mem_singleton_iff.mp ha) ▸ h.d_eq.trans h'.d_eq.symm
  · rintro _ ⟨i, rfl⟩
    exact (h.anchor_eq i).trans (h'.anchor_eq i).symm
  · intro i j a ha b hb
    match i, j, ha, hb with
    | 0, 0, ⟨i, hi⟩, ⟨j, hj⟩ => exact hi ▸ hj ▸ frame i j
    | 0, 1, ⟨i, hi⟩, hb => exact hi ▸ (Set.mem_singleton_iff.mp hb) ▸ last i
    | 1, 0, ha, ⟨i, hi⟩ =>
      rw [← hi, Set.mem_singleton_iff.mp ha, L.skew (e_mem i) ε_mem,
        L'.skew (part ▸ e_mem i) (part ▸ ε_mem), last]
    | 1, 1, ha, hb =>
      rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
      have zero {L : StrictDGLieAlgebroid 𝕜 R ((Fin 3 → R) × R)} (h : L.part = resonancePart R)
          (hε : ((0, 1) : (Fin 3 → R) × R) ∈ L.part 1) : L.bracket (0, 1) (0, 1) = 0 := by
        have := L.bracket_mem hε hε
        rwa [h] at this
      exact (zero h.part_eq ε_mem).trans (zero h'.part_eq (part ▸ ε_mem)).symm

namespace ResonanceData

variable {𝕜 R : Type} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R] (A : ResonanceData 𝕜 R)

/-- The derivations `Y₁ = x Z₁`, `Y₂ = y Z₁` and `Y₃ = (x² + y²) Z₂`. -/
def field : Fin 3 → Derivation 𝕜 R R :=
  ![A.x • A.rotation, A.y • A.rotation, (A.x ^ 2 + A.y ^ 2) • A.transverse]

/-- The anchor, which maps the standard basis of `R³` to the derivations `Y₁`, `Y₂`, `Y₃`. -/
def anchor : (Fin 3 → R) × R →ₗ[R] Derivation 𝕜 R R :=
  Fintype.linearCombination R A.field ∘ₗ LinearMap.fst R (Fin 3 → R) R

/-- The differential, given by `d ε = -y e₁ + x e₂`. -/
def differential : (Fin 3 → R) × R →ₗ[R] (Fin 3 → R) × R :=
  LinearMap.inl R (Fin 3 → R) R ∘ₗ LinearMap.toSpanSingleton R (Fin 3 → R) ![-A.y, A.x, 0] ∘ₗ
    LinearMap.snd R (Fin 3 → R) R

/-- The bracket of two elements. Up to the sign, the only nonzero bracket of two members of the
frame is `[e₁, e₂] = x e₁ + y e₂`. The other terms are the derivatives of the coefficients along the
anchor. -/
def lie (a b : (Fin 3 → R) × R) : (Fin 3 → R) × R :=
  ((a.1 0 * b.1 1 - a.1 1 * b.1 0) • ![A.x, A.y, 0] +
      ((fun i ↦ A.anchor a (b.1 i)) - fun i ↦ A.anchor b (a.1 i)),
    A.anchor a b.2 - A.anchor b a.2)

/-- The components of the bracket in the first factor. -/
private theorem resonanceAlgebroid_lie_fst (a b : (Fin 3 → R) × R) (i : Fin 3) :
    (A.lie a b).1 i = (a.1 0 * b.1 1 - a.1 1 * b.1 0) * ![A.x, A.y, 0] i +
      (A.anchor a (b.1 i) - A.anchor b (a.1 i)) := rfl

/-- The component of the bracket in the second factor. -/
private theorem resonanceAlgebroid_lie_snd (a b : (Fin 3 → R) × R) :
    (A.lie a b).2 = A.anchor a b.2 - A.anchor b a.2 := rfl

theorem lie_add (a b c : (Fin 3 → R) × R) : A.lie a (b + c) = A.lie a b + A.lie a c := by
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · simp only [resonanceAlgebroid_lie_fst, Prod.fst_add, Pi.add_apply, map_add, add_apply]
    ring
  · simp only [resonanceAlgebroid_lie_snd, Prod.snd_add, map_add, add_apply]
    ring

theorem add_lie (a b c : (Fin 3 → R) × R) : A.lie (a + b) c = A.lie a c + A.lie b c := by
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · simp only [resonanceAlgebroid_lie_fst, Prod.fst_add, Pi.add_apply, map_add, add_apply]
    ring
  · simp only [resonanceAlgebroid_lie_snd, Prod.snd_add, map_add, add_apply]
    ring

/-- The bracket as an additive map in each argument. -/
def bracket : (Fin 3 → R) × R →+ (Fin 3 → R) × R →+ (Fin 3 → R) × R :=
  AddMonoidHom.mk' (fun a ↦ AddMonoidHom.mk' (A.lie a) (A.lie_add a)) fun a b ↦
    AddMonoidHom.ext fun c ↦ A.add_lie a b c

theorem anchor_apply (a : (Fin 3 → R) × R) (g : R) :
    A.anchor a g = (a.1 0 * A.x + a.1 1 * A.y) * A.rotation g +
      a.1 2 * (A.x ^ 2 + A.y ^ 2) * A.transverse g := by
  simp only [anchor, field, LinearMap.comp_apply, LinearMap.fst_apply,
    Fintype.linearCombination_apply, Fin.sum_univ_three, add_apply, smul_apply, smul_eq_mul,
    Matrix.cons_val]
  ring

theorem anchor_lie (a b : (Fin 3 → R) × R) : A.anchor (A.lie a b) = ⁅A.anchor a, A.anchor b⁆ := by
  refine Derivation.ext fun g ↦ ?_
  have comm : A.rotation (A.transverse g) = A.transverse (A.rotation g) := by
    have h := DFunLike.congr_fun A.comm g
    rwa [Derivation.commutator_apply, zero_apply, sub_eq_zero] at h
  rw [Derivation.commutator_apply]
  simp only [anchor_apply, resonanceAlgebroid_lie_fst, map_add, Derivation.leibniz,
    Derivation.leibniz_pow, smul_eq_mul, A.rotation_x, A.rotation_y, A.transverse_x,
    A.transverse_y, comm]
  simp
  ring

/-- The values of the differential. -/
private theorem resonanceAlgebroid_differential (a : (Fin 3 → R) × R) :
    A.differential a = (a.2 • ![-A.y, A.x, 0], 0) := rfl

theorem anchor_differential (a : (Fin 3 → R) × R) : A.anchor (A.differential a) = 0 := by
  refine Derivation.ext fun g ↦ ?_
  rw [anchor_apply, resonanceAlgebroid_differential]
  simp
  ring

theorem lie_smul (a : (Fin 3 → R) × R) (h : R) (b : (Fin 3 → R) × R) :
    A.lie a (h • b) = h • A.lie a b + A.anchor a h • b := by
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · simp only [resonanceAlgebroid_lie_fst, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Derivation.leibniz, map_smul, smul_apply]
    ring
  · simp only [resonanceAlgebroid_lie_snd, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
      Derivation.leibniz, map_smul, smul_apply]
    ring

/-- The anchor only depends on the component in the first factor. -/
private theorem resonanceAlgebroid_anchor {a : (Fin 3 → R) × R} (h : a.1 = 0) :
    A.anchor a = 0 := by
  simp [anchor, h]

/-- The bracket of two elements without components in the first factor vanishes. -/
private theorem resonanceAlgebroid_lie_eq_zero {a b : (Fin 3 → R) × R} (ha : a.1 = 0)
    (hb : b.1 = 0) : A.lie a b = 0 := by
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · simp [resonanceAlgebroid_lie_fst, ha, hb]
  · simp [resonanceAlgebroid_lie_snd, resonanceAlgebroid_anchor, ha, hb]

theorem lie_mem {i j : ℕ} {a b : (Fin 3 → R) × R} (ha : a ∈ resonancePart R i)
    (hb : b ∈ resonancePart R j) : A.lie a b ∈ resonancePart R (i + j) := by
  match i, j with
  | 0, 0 =>
    refine ⟨(A.lie a b).1, Prod.ext rfl ?_⟩
    simp [resonanceAlgebroid_lie_snd, resonanceAlgebroid_snd ha, resonanceAlgebroid_snd hb]
  | 0, 1 =>
    refine ⟨(A.lie a b).2, Prod.ext (funext fun k ↦ ?_) rfl⟩
    simp [resonanceAlgebroid_lie_fst, resonanceAlgebroid_anchor, resonanceAlgebroid_fst hb]
  | 1, 0 =>
    refine ⟨(A.lie a b).2, Prod.ext (funext fun k ↦ ?_) rfl⟩
    simp [resonanceAlgebroid_lie_fst, resonanceAlgebroid_anchor, resonanceAlgebroid_fst ha]
  | 0, j + 2 =>
    obtain rfl : b = 0 := hb
    rw [show A.lie a 0 = 0 from map_zero (A.bracket a)]
    exact zero_mem _
  | i + 2, 0 =>
    obtain rfl : a = 0 := ha
    rw [show A.lie 0 b = 0 from DFunLike.congr_fun (map_zero A.bracket) b]
    exact zero_mem _
  | i + 1, j + 1 =>
    rw [A.resonanceAlgebroid_lie_eq_zero (resonanceAlgebroid_fst ha) (resonanceAlgebroid_fst hb)]
    exact zero_mem _

/-- The bracket is skew-symmetric, without signs. -/
private theorem resonanceAlgebroid_skew (a b : (Fin 3 → R) × R) : A.lie b a = -A.lie a b := by
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · simp only [resonanceAlgebroid_lie_fst, Prod.fst_neg, Pi.neg_apply]
    ring
  · simp only [resonanceAlgebroid_lie_snd, Prod.snd_neg]
    ring

theorem lie_skew {i j : ℕ} {a b : (Fin 3 → R) × R} (ha : a ∈ resonancePart R i)
    (hb : b ∈ resonancePart R j) : A.lie b a = -((-1 : R) ^ (i * j) • A.lie a b) := by
  rw [resonanceAlgebroid_skew]
  match i, j with
  | 0, j => simp
  | i, 0 => simp
  | i + 1, j + 1 =>
    simp [A.resonanceAlgebroid_lie_eq_zero (resonanceAlgebroid_fst ha) (resonanceAlgebroid_fst hb)]

/-- The Jacobi identity without signs. -/
private theorem resonanceAlgebroid_jacobi (a b c : (Fin 3 → R) × R) :
    A.lie a (A.lie b c) = A.lie (A.lie a b) c + A.lie b (A.lie a c) := by
  have h (u v : (Fin 3 → R) × R) (g : R) : A.anchor (A.lie u v) g =
      A.anchor u (A.anchor v g) - A.anchor v (A.anchor u g) := by
    rw [anchor_lie, Derivation.commutator_apply]
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · simp only [Prod.fst_add, Pi.add_apply, resonanceAlgebroid_lie_fst, h, map_add, map_sub,
      Derivation.leibniz, smul_eq_mul]
    simp only [anchor_apply]
    fin_cases i <;> simp [A.rotation_x, A.rotation_y, A.transverse_x, A.transverse_y] <;> ring
  · simp only [Prod.snd_add, resonanceAlgebroid_lie_snd, h, map_sub]
    ring

/-- **The graded Jacobi identity.** -/
theorem lie_jacobi {i j : ℕ} {a b : (Fin 3 → R) × R} (ha : a ∈ resonancePart R i)
    (hb : b ∈ resonancePart R j) (c : (Fin 3 → R) × R) :
    A.lie a (A.lie b c) = A.lie (A.lie a b) c + (-1 : R) ^ (i * j) • A.lie b (A.lie a c) := by
  rw [resonanceAlgebroid_jacobi]
  match i, j with
  | 0, j => simp
  | i, 0 => simp
  | i + 1, j + 1 =>
    have h := resonanceAlgebroid_fst ha
    rw [A.resonanceAlgebroid_lie_eq_zero (resonanceAlgebroid_fst hb), smul_zero]
    funext k
    simp [resonanceAlgebroid_lie_fst, resonanceAlgebroid_anchor, h]

theorem differential_mem {i : ℕ} {a : (Fin 3 → R) × R} (ha : a ∈ resonancePart R (i + 1)) :
    A.differential a ∈ resonancePart R i := by
  match i with
  | 0 => exact ⟨_, rfl⟩
  | i + 1 =>
    obtain rfl : a = 0 := ha
    rw [map_zero]
    exact zero_mem _

theorem differential_zero {a : (Fin 3 → R) × R} (ha : a ∈ resonancePart R 0) :
    A.differential a = 0 := by
  rw [resonanceAlgebroid_differential, resonanceAlgebroid_snd ha, zero_smul]
  rfl

theorem differential_differential (a : (Fin 3 → R) × R) :
    A.differential (A.differential a) = 0 := by
  rw [resonanceAlgebroid_differential, resonanceAlgebroid_differential, zero_smul]
  rfl

theorem anchor_zero {i : ℕ} {a : (Fin 3 → R) × R} (ha : a ∈ resonancePart R (i + 1)) :
    A.anchor a = 0 :=
  A.resonanceAlgebroid_anchor (resonanceAlgebroid_fst ha)

/-- The bracket of an element with a boundary. -/
private theorem resonanceAlgebroid_lie_differential (a b : (Fin 3 → R) × R) :
    A.lie a (A.differential b) = (A.anchor a b.2 • ![-A.y, A.x, 0], 0) := by
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · rw [resonanceAlgebroid_lie_fst, anchor_differential]
    simp only [resonanceAlgebroid_differential, Pi.smul_apply, smul_eq_mul, Derivation.leibniz]
    simp only [anchor_apply]
    fin_cases i <;> simp [A.rotation_x, A.rotation_y, A.transverse_x, A.transverse_y] <;> ring
  · rw [resonanceAlgebroid_lie_snd, anchor_differential]
    simp [resonanceAlgebroid_differential]

/-- **The differential is a derivation of the bracket.** -/
theorem differential_lie {i : ℕ} {a : (Fin 3 → R) × R} (ha : a ∈ resonancePart R i)
    (b : (Fin 3 → R) × R) :
    A.differential (A.lie a b) =
      A.lie (A.differential a) b + (-1 : R) ^ i • A.lie a (A.differential b) := by
  have sign : (-1 : R) ^ i • A.lie a (A.differential b) = A.lie a (A.differential b) := by
    match i with
    | 0 => simp
    | i + 1 =>
      have h : A.lie a (A.differential b) = 0 := by
        rw [resonanceAlgebroid_lie_differential, A.anchor_zero ha, zero_apply, zero_smul]
        rfl
      rw [h, smul_zero]
  rw [sign, A.resonanceAlgebroid_skew b (A.differential a), resonanceAlgebroid_lie_differential,
    resonanceAlgebroid_lie_differential, resonanceAlgebroid_differential,
    resonanceAlgebroid_lie_snd, sub_smul, Prod.neg_mk, neg_zero, Prod.mk_add_mk, add_zero,
    neg_add_eq_sub]

/-- **The strict dg Lie algebroid** with the bracket `[e₁, e₂] = x e₁ + y e₂` and the differential
`d ε = -y e₁ + x e₂`. -/
def algebroid : StrictDGLieAlgebroid 𝕜 R ((Fin 3 → R) × R) where
  part := resonancePart R
  isInternal := isInternal_resonancePart R
  d := A.differential
  bracket := A.bracket
  anchor := A.anchor
  d_mem := A.differential_mem
  d_zero := A.differential_zero
  d_d := A.differential_differential
  bracket_mem := A.lie_mem
  anchor_zero := A.anchor_zero
  skew := A.lie_skew
  jacobi := A.lie_jacobi
  leibniz := A.lie_smul
  d_bracket := A.differential_lie
  anchor_bracket := A.anchor_lie
  anchor_d := A.anchor_differential

/-- The dg Lie algebroid satisfies the conditions of Example 3.6. -/
theorem isResonanceModel_algebroid : IsResonanceModel A.x A.y A.field A.algebroid := by
  have single (a : (Fin 3 → R) × R) (i j : Fin 3) :
      A.anchor a ((Pi.single i 1 : Fin 3 → R) j) = 0 := by
    rw [Pi.single_apply]
    split_ifs <;> simp
  refine ⟨rfl, fun i ↦ (Fintype.linearCombination_apply_single R _ i 1).trans (one_smul R _),
    Prod.ext (one_smul R ![-A.y, A.x, 0]) rfl, Prod.ext (funext fun j ↦ ?_) ?_,
    fun i ↦ Prod.ext (funext fun j ↦ ?_) ?_, fun i ↦ Prod.ext (funext fun j ↦ ?_) ?_⟩
  · exact (A.resonanceAlgebroid_lie_fst _ _ j).trans (by simp [single])
  · exact (A.resonanceAlgebroid_lie_snd _ _).trans (by simp)
  · exact (A.resonanceAlgebroid_lie_fst _ _ j).trans (by simp [single])
  · exact (A.resonanceAlgebroid_lie_snd _ _).trans (by simp)
  · exact (A.resonanceAlgebroid_lie_fst _ _ j).trans (by simp [single])
  · exact (A.resonanceAlgebroid_lie_snd _ _).trans (by simp)

/-- The image of the anchor is the module generated by the derivations `Y₁`, `Y₂`, `Y₃`. -/
theorem range_anchor :
    LinearMap.range A.algebroid.anchor = Submodule.span R (Set.range A.field) := by
  change LinearMap.range (Fintype.linearCombination R A.field ∘ₗ LinearMap.fst R (Fin 3 → R) R) = _
  rw [LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr LinearMap.fst_surjective), Fintype.range_linearCombination]

/-- If two is invertible, then the dg Lie algebroid is the only one with the conditions of
Example 3.6. -/
theorem isResonanceModel_iff (two : IsUnit (2 : R))
    {L : StrictDGLieAlgebroid 𝕜 R ((Fin 3 → R) × R)} :
    IsResonanceModel A.x A.y A.field L ↔ L = A.algebroid :=
  ⟨fun h ↦ h.eq A.isResonanceModel_algebroid two, fun h ↦ h ▸ A.isResonanceModel_algebroid⟩

/-- The action of a derivation `D` of the ring on `R³ × R` for which the members `e₁`, `e₂`, `e₃`
and `ε` of the frame have the weights `1`, `1`, `2` and `2`. The product of an element `f` of the
ring with a member of the frame of the weight `w` is mapped to the product with `D f + w f`. If `D`
is the Euler field, then an element `a` has the weight `w` if `weightOperator D a = w a`. -/
def weightOperator (D : Derivation 𝕜 R R) (a : (Fin 3 → R) × R) : (Fin 3 → R) × R :=
  (fun i ↦ D (a.1 i) + resonanceWeight i * a.1 i, D a.2 + 2 * a.2)

/-- **The differential and the bracket have weight zero.** Let `D` be a derivation of the ring with
`D x = x` and `D y = y` that commutes with `Z₁` and `Z₂`, for example the Euler field. Then the
operator of the weights commutes with the differential and is a derivation of the bracket, and the
anchor turns it into the commutator with `D`. So the differential preserves the weights, and the
weight of a bracket is the sum of the weights. -/
theorem weightOperator_derivation {D : Derivation 𝕜 R R} (hx : D A.x = A.x) (hy : D A.y = A.y)
    (h₁ : ⁅D, A.rotation⁆ = 0) (h₂ : ⁅D, A.transverse⁆ = 0) :
    (∀ a, weightOperator D (A.algebroid.d a) = A.algebroid.d (weightOperator D a)) ∧
      (∀ a b, weightOperator D (A.algebroid.bracket a b) =
        A.algebroid.bracket (weightOperator D a) b + A.algebroid.bracket a (weightOperator D b)) ∧
      ∀ a, A.algebroid.anchor (weightOperator D a) = ⁅D, A.algebroid.anchor a⁆ := by
  have comm {Z : Derivation 𝕜 R R} (h : ⁅D, Z⁆ = 0) (g : R) : D (Z g) = Z (D g) := by
    have := DFunLike.congr_fun h g
    rwa [Derivation.commutator_apply, zero_apply, sub_eq_zero] at this
  -- the derivative of `ρ(a) g`
  have key (a : (Fin 3 → R) × R) (g : R) :
      D (A.anchor a g) = A.anchor a (D g) + A.anchor (weightOperator D a) g := by
    simp only [anchor_apply, map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, hx,
      hy, comm h₁, comm h₂, weightOperator]
    simp [resonanceWeight]
    ring
  have const (a : (Fin 3 → R) × R) (n : ℕ) (g : R) :
      A.anchor a (n * g) = n * A.anchor a g := by
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  refine ⟨fun a ↦ ?_, fun a b ↦ ?_, fun a ↦ Derivation.ext fun g ↦ ?_⟩
  · change weightOperator D (A.differential a) = A.differential (weightOperator D a)
    rw [resonanceAlgebroid_differential, resonanceAlgebroid_differential]
    refine Prod.ext (funext fun i ↦ ?_) (by simp [weightOperator])
    fin_cases i <;> simp [weightOperator, resonanceWeight, hx, hy] <;> ring
  · change weightOperator D (A.lie a b) =
      A.lie (weightOperator D a) b + A.lie a (weightOperator D b)
    refine Prod.ext (funext fun i ↦ ?_) ?_
    · have weight (u : (Fin 3 → R) × R) (i : Fin 3) :
          (weightOperator D u).1 i = D (u.1 i) + resonanceWeight i * u.1 i := rfl
      simp only [Prod.fst_add, Pi.add_apply, resonanceAlgebroid_lie_fst, weight, map_add, map_sub,
        Derivation.leibniz, smul_eq_mul, key, const]
      fin_cases i <;> simp [resonanceWeight, hx, hy] <;> ring
    · have weight (u : (Fin 3 → R) × R) : (weightOperator D u).2 = D u.2 + (2 : ℕ) * u.2 := by
        simp [weightOperator]
      simp only [Prod.snd_add, resonanceAlgebroid_lie_snd, weight, map_add, map_sub, key, const]
      ring
  · change A.anchor (weightOperator D a) g = _
    rw [Derivation.commutator_apply]
    exact eq_sub_of_add_eq' (key a g).symm

/-- The operator `h` of degree `-1` with `h e₃ = -η ε` and `h e₁ = h e₂ = 0`. -/
def homotopy (η : R) : (Fin 3 → R) × R →ₗ[R] (Fin 3 → R) × R :=
  LinearMap.inr R (Fin 3 → R) R ∘ₗ ((-η) • LinearMap.proj 2) ∘ₗ LinearMap.fst R (Fin 3 → R) R

/-- **The resonance is exact in the complex of derivations.** If `η` is annihilated by `Z₁` and
`Z₂`, then the operator `h` is a derivation of the bracket, and `d h + h d` is the derivation `Nᵀ`
with `e₃ ↦ η (y e₁ - x e₂)` that vanishes on the other members of the frame. -/
theorem homotopy_derivation {η : R} (h₁ : A.rotation η = 0) (h₂ : A.transverse η = 0) :
    (∀ {i : ℕ} {a : (Fin 3 → R) × R}, a ∈ resonancePart R i → ∀ b,
      homotopy η (A.lie a b) =
        A.lie (homotopy η a) b + (-1 : R) ^ i • A.lie a (homotopy η b)) ∧
      ∀ a, A.differential (homotopy η a) + homotopy η (A.differential a) =
        ((a.1 2 * η) • ![A.y, -A.x, 0], 0) := by
  have h (a : (Fin 3 → R) × R) : homotopy η a = (0, -η * a.1 2) := rfl
  refine ⟨fun {i a} ha b ↦ ?_, fun a ↦ ?_⟩
  · have sign : (-1 : R) ^ i • A.lie a (homotopy η b) = A.lie a (homotopy η b) := by
      match i with
      | 0 => simp
      | i + 1 => rw [A.resonanceAlgebroid_lie_eq_zero (resonanceAlgebroid_fst ha) rfl, smul_zero]
    have zero (u : (Fin 3 → R) × R) : A.anchor (homotopy η u) = 0 :=
      A.resonanceAlgebroid_anchor rfl
    have const (u : (Fin 3 → R) × R) : A.anchor u η = 0 := by rw [anchor_apply, h₁, h₂]; ring
    rw [sign]
    refine Prod.ext (funext fun k ↦ ?_) ?_
    · rw [Prod.fst_add, Pi.add_apply, resonanceAlgebroid_lie_fst, resonanceAlgebroid_lie_fst,
        zero, zero]
      simp [h]
    · rw [Prod.snd_add, resonanceAlgebroid_lie_snd, resonanceAlgebroid_lie_snd, zero, zero]
      simp [h, resonanceAlgebroid_lie_fst, const]
      ring
  · rw [h, h, resonanceAlgebroid_differential, resonanceAlgebroid_differential]
    refine Prod.ext (funext fun k ↦ ?_) ?_
    · fin_cases k <;> simp <;> ring
    · simp

end ResonanceData

/-! ### Smooth germs -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℕ}

theorem smoothNear_coordinate (p : E × Coord c) (i : Fin c) :
    SmoothNear (fun x : E × Coord c ↦ x.2 i) p :=
  .of_contDiff (contDiff_pi.mp contDiff_snd i)

/-- The germ of a normal coordinate. -/
def coordinateGerm (p : E × Coord c) (i : Fin c) : SmoothGerm p :=
  germAt (smoothNear_coordinate p i)

theorem smoothNear_firstRotation (p : E × Coord 4) : SmoothNear firstRotation p :=
  .of_contDiff contDiff_firstRotation

theorem smoothNear_secondRotation (p : E × Coord 4) : SmoothNear secondRotation p :=
  .of_contDiff contDiff_secondRotation

theorem alongField_rotations_comm (p : E × Coord 4) :
    ⁅alongField (smoothNear_firstRotation p), alongField (smoothNear_secondRotation p)⁆ = 0 :=
  alongField_comm _ _ (.of_forall lieBracket_rotations)

/-- The derivative of the germ of a coordinate along a field is the germ of its component. -/
private theorem resonanceAlgebroid_alongField {p : E × Coord c} {Y : E × Coord c → E × Coord c}
    (hY : SmoothNear Y p) {i : Fin c} {f : E × Coord c → ℝ} (hf : SmoothNear f p)
    (h : ∀ x, (Y x).2 i = f x) : alongField hY (coordinateGerm p i) = germAt hf := by
  rw [coordinateGerm, alongField_germAt, germAt_eq_iff]
  refine .of_forall fun x ↦ Eq.trans ?_ (h x)
  exact fderiv_coordinate i x (Y x)

theorem alongField_firstRotation_zero (p : E × Coord 4) :
    alongField (smoothNear_firstRotation p) (coordinateGerm p 0) = -coordinateGerm p 1 :=
  resonanceAlgebroid_alongField _ (smoothNear_coordinate p 1).neg fun _ ↦ rfl

theorem alongField_firstRotation_one (p : E × Coord 4) :
    alongField (smoothNear_firstRotation p) (coordinateGerm p 1) = coordinateGerm p 0 :=
  resonanceAlgebroid_alongField _ (smoothNear_coordinate p 0) fun _ ↦ rfl

theorem alongField_secondRotation_zero (p : E × Coord 4) :
    alongField (smoothNear_secondRotation p) (coordinateGerm p 0) = 0 :=
  resonanceAlgebroid_alongField _ (.const 0) fun _ ↦ rfl

theorem alongField_secondRotation_one (p : E × Coord 4) :
    alongField (smoothNear_secondRotation p) (coordinateGerm p 1) = 0 :=
  resonanceAlgebroid_alongField _ (.const 0) fun _ ↦ rfl

/-- The ring of smooth germs with the coordinates `x`, `y` and the two rotations. -/
def resonanceData (p : E × Coord 4) : ResonanceData ℝ (SmoothGerm p) where
  x := coordinateGerm p 0
  y := coordinateGerm p 1
  rotation := alongField (smoothNear_firstRotation p)
  transverse := alongField (smoothNear_secondRotation p)
  comm := by exact alongField_rotations_comm p
  rotation_x := by exact alongField_firstRotation_zero p
  rotation_y := by exact alongField_firstRotation_one p
  transverse_x := by exact alongField_secondRotation_zero p
  transverse_y := by exact alongField_secondRotation_one p

/-- The derivation along a multiple of a field is the multiple of the derivation. -/
private theorem resonanceAlgebroid_alongField_smul {p : E × Coord c}
    {Y Z : E × Coord c → E × Coord c} {h : E × Coord c → ℝ} (hY : SmoothNear Y p)
    (hh : SmoothNear h p) (hZ : SmoothNear Z p) (e : ∀ x, Z x = h x • Y x) :
    alongField hZ = germAt hh • alongField hY := by
  refine Derivation.ext fun g ↦ ?_
  obtain ⟨f, hf, rfl⟩ := exists_germAt g
  refine (germAt_eq_iff (hf := hf.fderiv_apply hZ) (hg := hh.mul (hf.fderiv_apply hY))).mpr
    (.of_forall fun x ↦ ?_)
  simp only [e, map_smul, smul_eq_mul]

/-- The derivations `x Z₁`, `y Z₁` and `(x² + y²) Z₂` are the derivations along the fields of the
example. -/
theorem resonanceData_field (p : E × Coord 4) (i : Fin 3) :
    (resonanceData p).field i = alongField (smoothNear_resonanceField i p) := by
  have q : SmoothNear (fun x : E × Coord 4 ↦ x.2 0 ^ 2 + x.2 1 ^ 2) p :=
    .of_contDiff (by fun_prop)
  fin_cases i
  · exact (resonanceAlgebroid_alongField_smul _ (smoothNear_coordinate p 0) _ fun _ ↦ rfl).symm
  · exact (resonanceAlgebroid_alongField_smul _ (smoothNear_coordinate p 1) _ fun _ ↦ rfl).symm
  · exact (resonanceAlgebroid_alongField_smul _ q _ fun _ ↦ rfl).symm

/-- In an algebra over the real numbers two is invertible. -/
theorem isUnit_two_of_real (R : Type) [CommRing R] [Algebra ℝ R] : IsUnit (2 : R) := by
  have := (IsUnit.mk0 (2 : ℝ) two_ne_zero).map (algebraMap ℝ R)
  rwa [map_ofNat] at this

/-- The dg Lie algebroid of the data at a point is the only one with the conditions of
Example 3.6. -/
theorem isResonanceModel_germ_iff {p : E × Coord 4}
    {A : StrictDGLieAlgebroid ℝ (SmoothGerm p) ((Fin 3 → SmoothGerm p) × SmoothGerm p)} :
    IsResonanceModel (coordinateGerm p 0) (coordinateGerm p 1)
      (fun i ↦ alongField (smoothNear_resonanceField i p)) A ↔ A = (resonanceData p).algebroid := by
  rw [← (resonanceData p).isResonanceModel_iff (isUnit_two_of_real _),
    funext (resonanceData_field p)]
  rfl

/-- **The dg Lie algebroid of the example** (Example 3.6). At every point, the resolution of the
module of the fields `Y₁`, `Y₂`, `Y₃` has exactly one structure of a strict dg Lie algebroid in
which `eᵢ` is mapped to `Yᵢ` by the anchor, `d ε = -y e₁ + x e₂`, `[e₁, e₂] = x e₁ + y e₂` and
`[eᵢ, e₃] = [eᵢ, ε] = 0`. -/
theorem existsUnique_resonance_algebroid (p : E × Coord 4) :
    ∃! A : StrictDGLieAlgebroid ℝ (SmoothGerm p) ((Fin 3 → SmoothGerm p) × SmoothGerm p),
      IsResonanceModel (coordinateGerm p 0) (coordinateGerm p 1)
        (fun i ↦ alongField (smoothNear_resonanceField i p)) A :=
  ⟨_, isResonanceModel_germ_iff.mpr rfl, fun _ ↦ isResonanceModel_germ_iff.mp⟩

/-- The two rotations commute with the Euler field. -/
theorem lieBracket_euler_rotations (x : E × Coord 4) :
    VectorField.lieBracket ℝ euler firstRotation x = 0 ∧
      VectorField.lieBracket ℝ euler secondRotation x = 0 := by
  have first : HomogeneousField 0 (firstRotation : E × Coord 4 → E × Coord 4) := fun s y t ↦
    Prod.ext (by simp [firstRotation]) (funext fun j ↦ by fin_cases j <;> simp [firstRotation])
  have second : HomogeneousField 0 (secondRotation : E × Coord 4 → E × Coord 4) := fun s y t ↦
    Prod.ext (by simp [secondRotation]) (funext fun j ↦ by fin_cases j <;> simp [secondRotation])
  constructor
  · rw [first.lieBracket_euler (contDiff_firstRotation.differentiable (by simp) x), Nat.cast_zero,
      zero_smul]
  · rw [second.lieBracket_euler (contDiff_secondRotation.differentiable (by simp) x), Nat.cast_zero,
      zero_smul]

/-- The derivative of a coordinate along the Euler field is the coordinate. -/
theorem alongField_euler_coordinate (p : E × Coord c) (i : Fin c) :
    alongField (smoothNear_euler p) (coordinateGerm p i) = coordinateGerm p i :=
  resonanceAlgebroid_alongField _ (smoothNear_coordinate p i) fun _ ↦ rfl

/-- **The differential and the bracket have weight zero** (Example 3.6), if the members `e₁`, `e₂`,
`e₃` and `ε` of the frame have the weights `1`, `1`, `2` and `2`. In other words, the operator that
the Euler field `D` and these weights define (`ResonanceData.weightOperator`) commutes with the
differential and is a derivation of the bracket. So the differential preserves the weights, and the
weight of a bracket is the sum of the weights. The anchor turns this operator into the commutator
with `D`. -/
theorem resonanceData_weight (p : E × Coord 4) :
    let A := (resonanceData p).algebroid
    let D := alongField (smoothNear_euler p)
    let W := ResonanceData.weightOperator D
    (∀ a, W (A.d a) = A.d (W a)) ∧
      (∀ a b, W (A.bracket a b) = A.bracket (W a) b + A.bracket a (W b)) ∧
        ∀ a, A.anchor (W a) = ⁅D, A.anchor a⁆ :=
  (resonanceData p).weightOperator_derivation (alongField_euler_coordinate p 0)
    (alongField_euler_coordinate p 1)
    (alongField_comm _ _ (.of_forall fun x ↦ (lieBracket_euler_rotations x).1))
    (alongField_comm _ _ (.of_forall fun x ↦ (lieBracket_euler_rotations x).2))

/-! ### Exactness -/

/-- **The dg Lie algebroid is a resolution** of the image of its anchor over every ring over which
the matrices of the resolution are exact. Let `φ` be a homomorphism from the polynomials to the
ring, and let `Z₁` and `Z₂` act on the images of the variables like the two rotations. If the images
of the matrices under `φ` are exact, then the elements of degree zero with zero anchor are
boundaries, and the differential is injective in degree `-1`. -/
theorem ResonanceData.exact_of_matrix {V : Opens E} {R : Type} [CommRing R] [Algebra ℝ R]
    (A : ResonanceData ℝ R) (φ : Poly V 4 →+* R) (hx : φ (X 0) = A.x) (hy : φ (X 1) = A.y)
    (first : ∀ j, A.rotation (φ (X j)) = ![-φ (X 1), φ (X 0), 0, 0] j)
    (second : ∀ j, A.transverse (φ (X j)) = ![0, 0, -φ (X 3), φ (X 2)] j)
    (injective : Function.Injective ((resonanceRelation V).map φ).mulVec)
    (exact : Function.Exact ((resonanceRelation V).map φ).mulVec
      ((resonanceAnchor V).map φ).mulVec) :
    (∀ a ∈ A.algebroid.part 0, A.algebroid.anchor a = 0 →
      ∃ b ∈ A.algebroid.part 1, A.algebroid.d b = a) ∧
        ∀ a ∈ A.algebroid.part 1, A.algebroid.d a = 0 → a = 0 := by
  -- the differential is the relation of the resolution
  have relation (g : R) :
      (A.algebroid.d (0, g)).1 = ((resonanceRelation V).map φ).mulVec fun _ ↦ g := by
    funext i
    change g * ![-A.y, A.x, 0] i = _
    fin_cases i <;> simp [resonanceRelation, Matrix.mulVec, dotProduct, hx, hy, mul_comm]
  constructor
  · rintro _ ⟨u, rfl⟩ zero
    -- the components of the anchor are its values on the coordinates
    have cycle : ((resonanceAnchor V).map φ).mulVec u = 0 := by
      funext j
      refine .trans ?_ ((A.anchor_apply _ _).symm.trans (DFunLike.congr_fun zero (φ (X j))))
      rw [first, second, ← hx, ← hy]
      fin_cases j <;> simp [resonanceAnchor, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    obtain ⟨w, hw⟩ := (exact u).mp cycle
    have const : (fun _ ↦ w 0) = w := funext fun i ↦ congrArg w (Subsingleton.elim 0 i)
    exact ⟨(0, w 0), ⟨_, rfl⟩,
      Prod.ext ((relation (w 0)).trans ((congrArg _ const).trans hw)) rfl⟩
  · rintro _ ⟨g, rfl⟩ zero
    have h := (relation g).symm.trans (congrArg Prod.fst zero)
    exact Prod.ext rfl (congrFun (injective (h.trans (Matrix.mulVec_zero _).symm)) 0)

/-- The germ of a variable of the polynomial ring is the germ of the coordinate. -/
theorem toGerm_X {V : Opens E} (s : V) (y : Coord c) (i : Fin c) :
    toGerm s y (X i) = coordinateGerm ((s : E), y) i := by
  refine (germAt_eq_iff (hf := smoothNear_value _ s y)).mpr ?_
  filter_upwards [(isOpen_tube V c).mem_nhds s.2] with x hx using value_X i hx

/-- **The dg Lie algebroid is a resolution** of the module of the fields: the elements of degree
zero with zero anchor are boundaries, and the differential is injective in degree `-1`. -/
theorem resonanceData_exact [FiniteDimensional ℝ E] (p : E × Coord 4) :
    let A := (resonanceData p).algebroid
    (∀ a ∈ A.part 0, A.anchor a = 0 → ∃ b ∈ A.part 1, A.d b = a) ∧
      ∀ a ∈ A.part 1, A.d a = 0 → a = 0 := by
  let s : (⊤ : Opens E) := ⟨p.1, trivial⟩
  let φ : Poly (⊤ : Opens E) 4 →+* SmoothGerm p := toGerm s p.2
  have hφ (i : Fin 4) : φ (X i) = coordinateGerm p i := toGerm_X s p.2 i
  obtain ⟨injective, exact⟩ :=
    (GradedComplex.ofTwo_smoothExact_iff _ _).mp (resonance_smoothExact s p.2)
  refine (resonanceData p).exact_of_matrix φ (hφ 0) (hφ 1) (fun j ↦ ?_) (fun j ↦ ?_) injective exact
  · simp only [hφ]
    fin_cases j
    exacts [alongField_firstRotation_zero _, alongField_firstRotation_one _,
      resonanceAlgebroid_alongField _ (.const 0) fun _ ↦ rfl,
      resonanceAlgebroid_alongField _ (.const 0) fun _ ↦ rfl]
  · simp only [hφ]
    fin_cases j
    exacts [alongField_secondRotation_zero _, alongField_secondRotation_one _,
      resonanceAlgebroid_alongField _ (smoothNear_coordinate _ 3).neg fun _ ↦ rfl,
      resonanceAlgebroid_alongField _ (smoothNear_coordinate _ 2) fun _ ↦ rfl]

/-! ### The resonance -/

/-- The derivative of a function of the parameter along a vertical field vanishes. -/
theorem alongField_parameter {p : E × Coord c} {Y : E × Coord c → E × Coord c}
    (hY : SmoothNear Y p) (vertical : ∀ x, (Y x).1 = 0) {η : E → ℝ}
    (hη : SmoothNear (fun x : E × Coord c ↦ η x.1) p) : alongField hY (germAt hη) = 0 := by
  rw [alongField_germAt]
  refine (germAt_eq_iff (hg := .const 0)).mpr (hη.mono fun x hx ↦ ?_)
  have const : (fun t : ℝ ↦ η (x + t • Y x).1) = fun _ ↦ η x.1 := funext fun t ↦ by simp [vertical]
  have line := (hx.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt (Y x)
  rw [HasLineDerivAt, const] at line
  exact line.unique (hasDerivAt_const 0 _)

/-- **The resonance is exact in the complex of derivations.** Let `η` be a smooth function of the
parameter. The operator `h` with `h e₃ = -η ε` and `h e₁ = h e₂ = 0` is a derivation of degree `-1`
of the bracket, and `d h + h d` is the derivation `Nᵀ` with `e₃ ↦ η (y e₁ - x e₂)`. -/
theorem resonanceData_homotopy_derivation {η : E → ℝ} {p : E × Coord 4}
    (hη : SmoothNear (fun x : E × Coord 4 ↦ η x.1) p) :
    let A := (resonanceData p).algebroid
    let h := ResonanceData.homotopy (germAt hη)
    (∀ {i : ℕ} {a : (Fin 3 → SmoothGerm p) × SmoothGerm p}, a ∈ A.part i → ∀ b,
      h (A.bracket a b) = A.bracket (h a) b + (-1 : SmoothGerm p) ^ i • A.bracket a (h b)) ∧
      ∀ a, A.d (h a) + h (A.d a) =
        ((a.1 2 * germAt hη) • ![coordinateGerm p 1, -coordinateGerm p 0, 0], 0) :=
  (resonanceData p).homotopy_derivation (alongField_parameter _ (fun _ ↦ rfl) hη)
    (alongField_parameter _ (fun _ ↦ rfl) hη)

end Resolution
