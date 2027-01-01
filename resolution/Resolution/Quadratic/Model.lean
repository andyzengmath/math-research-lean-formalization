module

public import Resolution.Quadratic.Coefficients
public import Resolution.Quadratic.Tail

/-!
# Differential, anchor and bracket of a quadratic form on a bundle

The functions on the total space of a bundle are described by a ring `R` with the fibre coordinates
`ξᵢ` and the fibre derivatives `∂ᵢ`. A symmetric matrix `B` of functions that are constant along the
fibres defines on the exterior powers of `Rⁿ`

* the differential, which is the contraction with `f = B ξ` in the degrees at least three;
* the anchor, which sends `eᵢ ∧ eⱼ` to `fᵢ ∂ⱼ - fⱼ ∂ᵢ`;
* the bracket `[a, b] = {a, b} + ρ(a) b - ρ(b) a`, where `{·, ·}` is the bracket defined by `B` and
  the derivations `ρ(a)`, `ρ(b)` act on the coefficients.

This file contains the elementary properties of these operations.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra
open scoped Matrix

namespace Resolution

/-- The functions `R` on the total space of a bundle with fibre `𝕜ⁿ`, with the fibre coordinates
`coordinate i`, the derivatives `vertical i` in the fibre directions, and a symmetric matrix `form`
of functions that are constant along the fibres. -/
structure QuadraticData (𝕜 R : Type) [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R] (n : ℕ) where
  /-- The fibre coordinates. -/
  coordinate : Fin n → R
  /-- The derivatives in the fibre directions. -/
  vertical : Fin n → Derivation 𝕜 R R
  /-- The coefficients of the family of symmetric forms. -/
  form : Matrix (Fin n) (Fin n) R
  vertical_comm : ∀ i j, ⁅vertical i, vertical j⁆ = 0
  vertical_coordinate : ∀ i j, vertical i (coordinate j) = if i = j then 1 else 0
  vertical_form : ∀ i j k, vertical i (form j k) = 0
  symm : form.IsSymm

/-- The component of degree zero of the contraction with a covector is the value of the covector
at the component of degree one. -/
private theorem algebraMapInv_contractLeft {R : Type} [CommRing R] {n : ℕ}
    (g : Module.Dual R (Fin n → R)) (x : ExteriorAlgebra R (Fin n → R)) :
    ExteriorAlgebra.algebraMapInv (contractLeft g x) = g (ExteriorAlgebra.ιInv x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    have hr : algebraMap R (ExteriorAlgebra R (Fin n → R)) r ∈ ⋀[R]^0 (Fin n → R) := by
      rw [ExteriorAlgebra.exteriorPower, pow_zero]
      exact Submodule.algebraMap_mem r
    rw [contractLeft_algebraMap, map_zero, ιInv_eq_zero zero_ne_one hr, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x v hx =>
    rw [contractLeft_ι_mul, ιInv_ι_mul, map_sub, map_smul, map_mul, map_smul]
    simp [ExteriorAlgebra.algebraMapInv, mul_comm]

namespace QuadraticData

variable {𝕜 R : Type} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R] {n : ℕ} (A : QuadraticData 𝕜 R n)

/-- The components `fᵢ = ∑ⱼ Bᵢⱼ ξⱼ` of the covector `B(ξ, ·)`. -/
def gradient (i : Fin n) : R := ∑ j, A.form i j * A.coordinate j

/-- The contraction with the covector `B(ξ, ·)`. -/
def contraction : ExteriorAlgebra R (Fin n → R) →ₗ[R] ExteriorAlgebra R (Fin n → R) :=
  contractLeft (covector A.gradient)

/-- The vertical derivation with the given components. -/
def field : (Fin n → R) →ₗ[R] Derivation 𝕜 R R := Fintype.linearCombination R A.vertical

/-- The anchor: the vertical derivation whose components are those of the contraction of the
argument with `B(ξ, ·)` in exterior degree one. It only depends on the component of degree two. -/
def anchor : ExteriorAlgebra R (Fin n → R) →ₗ[R] Derivation 𝕜 R R :=
  A.field ∘ₗ ExteriorAlgebra.ιInv ∘ₗ A.contraction

/-- The differential: the contraction with `B(ξ, ·)`, without its component of exterior
degree one. -/
def differential : ExteriorAlgebra R (Fin n → R) →ₗ[R] ExteriorAlgebra R (Fin n → R) :=
  A.contraction - ExteriorAlgebra.ι R ∘ₗ ExteriorAlgebra.ιInv ∘ₗ A.contraction

/-- The bracket: the bracket defined by the form, corrected by the derivatives of the
coefficients along the anchors. -/
def bracket : ExteriorAlgebra R (Fin n → R) →+ ExteriorAlgebra R (Fin n → R) →+
    ExteriorAlgebra R (Fin n → R) :=
  AddMonoidHom.mk' (fun a ↦ AddMonoidHom.mk' (fun b ↦
    bigBracket A.form a b + onCoefficients (A.anchor a) b - onCoefficients (A.anchor b) a)
      fun b b' ↦ by
        simp only [map_add, onCoefficients_add]
        abel)
    fun a a' ↦ by
      ext b
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, LinearMap.add_apply,
        onCoefficients_add]
      abel

theorem bracket_apply (a b : ExteriorAlgebra R (Fin n → R)) : A.bracket a b =
    bigBracket A.form a b + onCoefficients (A.anchor a) b - onCoefficients (A.anchor b) a := rfl

theorem vertical_gradient (i j : Fin n) : A.vertical i (A.gradient j) = A.form i j := by
  simp [gradient, A.vertical_form, A.vertical_coordinate, A.symm.apply i j]

/-- The value of a vertical derivation at a function. -/
theorem field_apply (v : Fin n → R) (h : R) :
    A.field v h = ∑ i, v i * A.vertical i h := by
  simp [field, Fintype.linearCombination_apply]

/-- Vertical derivations annihilate the coefficients of the form. -/
theorem field_form (v : Fin n → R) (i j : Fin n) : A.field v (A.form i j) = 0 := by
  simp [A.field_apply, A.vertical_form]

theorem field_gradient (v : Fin n → R) (j : Fin n) :
    A.field v (A.gradient j) = ∑ i, v i * A.form i j := by
  simp [A.field_apply, A.vertical_gradient]

/-- Vertical derivations annihilate the coefficients of a product of vectors whose components are
constant along the fibres. -/
theorem onCoefficients_field_ιMulti {p : ℕ} {u : Fin p → Fin n → R}
    (hu : ∀ k i j, A.vertical k (u i j) = 0) (v : Fin n → R) :
    onCoefficients (A.field v) (ExteriorAlgebra.ιMulti R p u) = 0 := by
  induction p with
  | zero =>
    -- the Leibniz rule for `1 * 1 = 1` shows that the unit is annihilated
    have h := onCoefficients_mul (A.field v) (1 : ExteriorAlgebra R (Fin n → R)) 1
    rw [mul_one, mul_one, one_mul, left_eq_add] at h
    rw [ExteriorAlgebra.ιMulti_zero_apply, h]
  | succ p ih =>
    have h : (fun i ↦ A.field v (u 0 i)) = 0 := by
      ext i
      simp [A.field_apply, hu]
    rw [ExteriorAlgebra.ιMulti_succ_apply, onCoefficients_mul, onCoefficients_ι, h, map_zero,
      zero_mul, zero_add, ih (u := Matrix.vecTail u) fun k i j ↦ hu k i.succ j, mul_zero]

/-- The anchor is the vertical derivation given by the component of degree one of the
contraction. -/
private theorem anchor_eq_field_ιInv (a : ExteriorAlgebra R (Fin n → R)) :
    A.anchor a = A.field (ExteriorAlgebra.ιInv (A.contraction a)) := rfl

/-- The anchor of a product of two vectors. -/
theorem anchor_ι_mul_ι (u v : Fin n → R) :
    A.anchor (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) =
      (∑ i, u i * A.gradient i) • A.field v - (∑ i, v i * A.gradient i) • A.field u := by
  have h : A.contraction (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) =
      ExteriorAlgebra.ι R ((∑ i, u i * A.gradient i) • v - (∑ i, v i * A.gradient i) • u) := by
    rw [contraction, contractLeft_ι_mul, contractLeft_ι, ← Algebra.commutes, ← Algebra.smul_def,
      covector_apply, covector_apply, map_sub, map_smul, map_smul]
  rw [anchor_eq_field_ιInv, h, ExteriorAlgebra.ι_leftInverse, map_sub, map_smul, map_smul]

/-- The anchor vanishes in all exterior degrees except two. -/
theorem anchor_eq_zero {k : ℕ} (hk : k ≠ 2) {a : ExteriorAlgebra R (Fin n → R)}
    (ha : a ∈ ⋀[R]^k (Fin n → R)) : A.anchor a = 0 := by
  have h : ExteriorAlgebra.ιInv (A.contraction a) = 0 := by
    cases k with
    | zero =>
      rw [ExteriorAlgebra.exteriorPower, pow_zero] at ha
      obtain ⟨r, rfl⟩ := Submodule.mem_one.1 ha
      rw [contraction, contractLeft_algebraMap, map_zero]
    | succ k => exact ιInv_eq_zero (by lia) (contractLeft_mem _ ha)
  rw [anchor_eq_field_ιInv, h, map_zero]

/-- The differential is the contraction without its component of degree one. -/
private theorem differential_eq_contraction_sub (a : ExteriorAlgebra R (Fin n → R)) :
    A.differential a =
      A.contraction a - ExteriorAlgebra.ι R (ExteriorAlgebra.ιInv (A.contraction a)) := rfl

/-- The differential vanishes in exterior degree two. -/
theorem differential_eq_zero {a : ExteriorAlgebra R (Fin n → R)} (ha : a ∈ ⋀[R]^2 (Fin n → R)) :
    A.differential a = 0 := by
  have h : A.contraction a ∈ ⋀[R]^1 (Fin n → R) := contractLeft_mem _ ha
  rw [ExteriorAlgebra.exteriorPower, pow_one] at h
  obtain ⟨v, hv⟩ := h
  rw [differential_eq_contraction_sub, ← hv, ExteriorAlgebra.ι_leftInverse, sub_self]

/-- In exterior degree at least three the differential is the contraction with `B(ξ, ·)`. -/
theorem differential_eq_contraction {i : ℕ} {a : ExteriorAlgebra R (Fin n → R)}
    (ha : a ∈ ⋀[R]^(i + 3) (Fin n → R)) : A.differential a = A.contraction a := by
  have h : A.contraction a ∈ ⋀[R]^(i + 2) (Fin n → R) := contractLeft_mem _ ha
  rw [differential_eq_contraction_sub, ιInv_eq_zero (by lia) h, map_zero, sub_zero]

/-- The contraction annihilates the image of the differential. -/
private theorem contraction_differential (a : ExteriorAlgebra R (Fin n → R)) :
    A.contraction (A.differential a) = 0 := by
  have h : A.contraction (A.contraction a) = 0 := contractLeft_contractLeft _ a
  -- the covector annihilates the component of degree one, since the contraction has square zero
  have h' : covector A.gradient (ExteriorAlgebra.ιInv (A.contraction a)) = 0 := by
    rw [← algebraMapInv_contractLeft]
    exact (congrArg _ h).trans (map_zero _)
  have h'' : A.contraction (ExteriorAlgebra.ι R (ExteriorAlgebra.ιInv (A.contraction a))) = 0 :=
    (contractLeft_ι _ _ _).trans (by rw [h', map_zero])
  rw [differential_eq_contraction_sub, map_sub, h, h'', sub_zero]

theorem differential_differential (a : ExteriorAlgebra R (Fin n → R)) :
    A.differential (A.differential a) = 0 := by
  rw [differential_eq_contraction_sub, contraction_differential, map_zero, map_zero, sub_zero]

theorem anchor_differential (a : ExteriorAlgebra R (Fin n → R)) :
    A.anchor (A.differential a) = 0 := by
  rw [anchor_eq_field_ιInv, contraction_differential, map_zero, map_zero]

theorem differential_mem_exteriorTail {a : ExteriorAlgebra R (Fin n → R)}
    (ha : a ∈ exteriorTail R n) : A.differential a ∈ exteriorTail R n := by
  refine Submodule.iSup_induction _ (motive := fun a ↦ A.differential a ∈ exteriorTail R n) ha
    (fun i a ha ↦ ?_) ?_ fun a b ha hb ↦ ?_
  · cases i with
    | zero =>
      rw [A.differential_eq_zero ha]
      exact zero_mem _
    | succ i =>
      rw [A.differential_eq_contraction ha]
      exact exteriorPower_le_exteriorTail R n (Nat.le_add_left 2 i) (contractLeft_mem _ ha)
  · rw [map_zero]
    exact zero_mem _
  · rw [map_add]
    exact add_mem ha hb

/-- The derivative of an element of exterior degree `j + 2` along the anchor of an element of
exterior degree `i + 2` has exterior degree `i + j + 2`, since the anchor vanishes if `i ≠ 0`. -/
private theorem onCoefficients_anchor_mem {i j : ℕ} {a b : ExteriorAlgebra R (Fin n → R)}
    (ha : a ∈ ⋀[R]^(i + 2) (Fin n → R)) (hb : b ∈ ⋀[R]^(j + 2) (Fin n → R)) :
    onCoefficients (A.anchor a) b ∈ ⋀[R]^(i + j + 2) (Fin n → R) := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [zero_add]
    exact onCoefficients_mem _ hb
  · rw [A.anchor_eq_zero (by lia) ha, onCoefficients_zero]
    exact zero_mem _

theorem bracket_mem {i j : ℕ} {a b : ExteriorAlgebra R (Fin n → R)}
    (ha : a ∈ ⋀[R]^(i + 2) (Fin n → R)) (hb : b ∈ ⋀[R]^(j + 2) (Fin n → R)) :
    A.bracket a b ∈ ⋀[R]^(i + j + 2) (Fin n → R) := by
  have h : bigBracket A.form a b ∈ ⋀[R]^(i + 1 + (j + 1)) (Fin n → R) :=
    bigBracket_mem A.form ha hb
  have h' := A.onCoefficients_anchor_mem hb ha
  rw [show i + 1 + (j + 1) = i + j + 2 by lia] at h
  rw [add_comm j i] at h'
  rw [bracket_apply]
  exact sub_mem (add_mem h (A.onCoefficients_anchor_mem ha hb)) h'

theorem bracket_mem_exteriorTail {a b : ExteriorAlgebra R (Fin n → R)}
    (ha : a ∈ exteriorTail R n) (hb : b ∈ exteriorTail R n) :
    A.bracket a b ∈ exteriorTail R n := by
  refine Submodule.iSup_induction _ (motive := fun a ↦ A.bracket a b ∈ exteriorTail R n) ha
    (fun i a ha ↦ ?_) ?_ fun a a' ha ha' ↦ ?_
  · refine Submodule.iSup_induction _ (motive := fun b ↦ A.bracket a b ∈ exteriorTail R n) hb
      (fun j b hb ↦ ?_) ?_ fun b b' hb hb' ↦ ?_
    · exact exteriorPower_le_exteriorTail R n (Nat.le_add_left 2 (i + j)) (A.bracket_mem ha hb)
    · rw [map_zero]
      exact zero_mem _
    · rw [map_add]
      exact add_mem hb hb'
  · rw [map_zero, AddMonoidHom.zero_apply]
    exact zero_mem _
  · rw [map_add, AddMonoidHom.add_apply]
    exact add_mem ha ha'

/-- The sign `(-1)ⁱʲ` does not change the derivative along the anchor of an element of exterior
degree `i + 2`, since the anchor vanishes if `i ≠ 0`. -/
private theorem neg_one_pow_smul_onCoefficients_anchor {i : ℕ} (j : ℕ)
    {a : ExteriorAlgebra R (Fin n → R)} (ha : a ∈ ⋀[R]^(i + 2) (Fin n → R))
    (b : ExteriorAlgebra R (Fin n → R)) :
    (-1 : R) ^ (i * j) • onCoefficients (A.anchor a) b = onCoefficients (A.anchor a) b := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [zero_mul, pow_zero, one_smul]
  · rw [A.anchor_eq_zero (by lia) ha, onCoefficients_zero, smul_zero]

theorem bracket_skew {i j : ℕ} {a b : ExteriorAlgebra R (Fin n → R)}
    (ha : a ∈ ⋀[R]^(i + 2) (Fin n → R)) (hb : b ∈ ⋀[R]^(j + 2) (Fin n → R)) :
    A.bracket b a = -((-1 : R) ^ (i * j) • A.bracket a b) := by
  have sign : (-1 : R) ^ ((i + 2) * (j + 2)) = (-1) ^ (i * j) := by
    rw [show (i + 2) * (j + 2) = i * j + 2 * (i + j + 2) by ring, pow_add, pow_mul (-1 : R) 2,
      neg_one_sq, one_pow, mul_one]
  have h := A.neg_one_pow_smul_onCoefficients_anchor i hb a
  rw [mul_comm j i] at h
  rw [bracket_apply, bracket_apply, bigBracket_skew A.symm ha hb, sign, smul_sub, smul_add,
    A.neg_one_pow_smul_onCoefficients_anchor j ha b, h]
  abel

theorem bracket_smul (a : ExteriorAlgebra R (Fin n → R)) (h : R)
    (b : ExteriorAlgebra R (Fin n → R)) :
    A.bracket a (h • b) = h • A.bracket a b + A.anchor a h • b := by
  rw [bracket_apply, bracket_apply, map_smul, map_smul A.anchor, onCoefficients_smul,
    onCoefficients_smul_right, smul_sub, smul_add]
  abel

/-- The bracket of two products of vectors whose components are constant along the fibres is the sum
over `i` and `j` of `(-1)ᵖ⁺ⁱ⁺ʲ B(uᵢ, vⱼ)` times the product of the remaining `u` and the remaining
`v`. The products have `p + 1` and `q + 1` factors, and the indices start at zero. -/
theorem bracket_ιMulti {p q : ℕ} {u : Fin (p + 1) → Fin n → R} {v : Fin (q + 1) → Fin n → R}
    (hu : ∀ k i j, A.vertical k (u i j) = 0) (hv : ∀ k i j, A.vertical k (v i j) = 0) :
    A.bracket (ExteriorAlgebra.ιMulti R (p + 1) u) (ExteriorAlgebra.ιMulti R (q + 1) v) =
      ∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
        ((-1) ^ (p + i + j : ℕ) * (u i ⬝ᵥ A.form *ᵥ v j)) •
          (ExteriorAlgebra.ιMulti R p (i.removeNth u) *
            ExteriorAlgebra.ιMulti R q (j.removeNth v)) := by
  rw [bracket_apply, anchor_eq_field_ιInv, anchor_eq_field_ιInv, A.onCoefficients_field_ιMulti hu,
    A.onCoefficients_field_ιMulti hv, add_zero, sub_zero, bigBracket_ιMulti]

/-- Let `φ : S → R` be a homomorphism to the functions that are constant along the fibres, for
example from the functions on the base, and let the form of `A` be the image of a matrix `B` over
`S`. Then the formula for the bracket of products of vectors holds over `S`. -/
theorem bracket_ιMulti_map {S : Type} [CommRing S] (φ : S →+* R) {B : Matrix (Fin n) (Fin n) S}
    (form : A.form = B.map φ) (const : ∀ i b, A.vertical i (φ b) = 0) {p q : ℕ}
    (u : Fin (p + 1) → Fin n → S) (v : Fin (q + 1) → Fin n → S) :
    A.bracket (ExteriorAlgebra.ιMulti R (p + 1) fun k ↦ φ ∘ u k)
        (ExteriorAlgebra.ιMulti R (q + 1) fun k ↦ φ ∘ v k) =
      ∑ i : Fin (p + 1), ∑ j : Fin (q + 1), ((-1) ^ (p + i + j : ℕ) * φ (u i ⬝ᵥ B *ᵥ v j)) •
        (ExteriorAlgebra.ιMulti R p (fun k ↦ φ ∘ i.removeNth u k) *
          ExteriorAlgebra.ιMulti R q fun k ↦ φ ∘ j.removeNth v k) := by
  have dot (x y : Fin n → S) : (φ ∘ x) ⬝ᵥ A.form *ᵥ (φ ∘ y) = φ (x ⬝ᵥ B *ᵥ y) := by
    rw [form, RingHom.map_dotProduct]
    exact congrArg _ (funext fun i ↦ (RingHom.map_mulVec φ B y i).symm)
  refine (A.bracket_ιMulti (u := fun k ↦ φ ∘ u k) (v := fun k ↦ φ ∘ v k) (fun _ _ _ ↦ const _ _)
    fun _ _ _ ↦ const _ _).trans ?_
  simp only [dot]
  rfl

end QuadraticData

end Resolution
