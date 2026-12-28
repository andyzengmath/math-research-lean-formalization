module

public import Resolution.Quadratic.Contraction
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

/-!
# The bracket of exterior elements defined by a symmetric matrix

A symmetric matrix `B` over `R` defines on the exterior algebra of `Rⁿ` the bracket
`{x, y} = ∑ Bᵢⱼ ± (eᵢ* ⌟ x) ∧ (eⱼ* ⌟ y)`. It lowers the exterior degree by two, is graded skew, is a
derivation in each argument, satisfies the graded Jacobi identity, and equals `B(u, v)` on vectors.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra
open scoped Matrix

namespace Resolution

section Exterior

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

/-- The contraction with a covector is a graded derivation of the exterior product. -/
theorem contractLeft_mul (f : Module.Dual R M) (x y : ExteriorAlgebra R M) :
    contractLeft f (x * y) = contractLeft f x * y + involute x * contractLeft f y := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp [contractLeft_algebraMap_mul]
  | add x₁ x₂ h₁ h₂ =>
    simp only [add_mul, map_add, h₁, h₂]
    abel
  | ι_mul x v h =>
    rw [mul_assoc, contractLeft_ι_mul, h, contractLeft_ι_mul, map_mul, involute_ι]
    simp only [sub_mul, smul_mul_assoc, mul_add, mul_assoc, neg_mul]
    abel

/-- The contraction with a covector anticommutes with the grading involution. -/
theorem contractLeft_involute (f : Module.Dual R M) (x : ExteriorAlgebra R M) :
    contractLeft f (involute x) = -involute (contractLeft f x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂, neg_add]
  | ι_mul x v h =>
    rw [map_mul, involute_ι, neg_mul, map_neg, contractLeft_ι_mul, h, contractLeft_ι_mul, map_sub,
      map_smul, map_mul, involute_ι, mul_neg, neg_mul]

/-- The grading involution multiplies the elements of degree `k` by `(-1)ᵏ`. -/
theorem involute_of_mem_exteriorPower {k : ℕ} {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^k M) :
    involute x = (-1 : R) ^ k • x := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add x₁ x₂ i _ _ h₁ h₂ => rw [map_add, h₁, h₂, smul_add]
  | mem_mul m hm i x _ h =>
    obtain ⟨v, rfl⟩ := hm
    rw [map_mul, h, involute_ι]
    simp [pow_succ]

/-- A vector moves past an exterior element at the cost of the grading involution. -/
private theorem mul_ι_eq_ι_mul_involute (x : ExteriorAlgebra R M) (v : M) :
    x * ExteriorAlgebra.ι R v = ExteriorAlgebra.ι R v * involute x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
  | add x₁ x₂ h₁ h₂ => rw [add_mul, h₁, h₂, map_add, mul_add]
  | ι_mul x w h =>
    rw [mul_assoc, h, ← mul_assoc, eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap w v),
      map_mul, involute_ι, neg_mul, neg_mul, mul_neg, mul_assoc]

/-- The exterior product is graded commutative. -/
theorem mul_comm_of_mem_exteriorPower {p q : ℕ} {x y : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^p M)
    (hy : y ∈ ⋀[R]^q M) : x * y = (-1 : R) ^ (p * q) • (y * x) := by
  induction hy using Submodule.pow_induction_on_left' with
  | algebraMap r => simp [Algebra.commutes]
  | add y₁ y₂ i _ _ h₁ h₂ => rw [mul_add, h₁, h₂, add_mul, smul_add]
  | mem_mul m hm i y _ h =>
    obtain ⟨v, rfl⟩ := hm
    rw [← mul_assoc, mul_ι_eq_ι_mul_involute, involute_of_mem_exteriorPower hx, mul_smul_comm,
      smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul, ← pow_add, mul_assoc,
      Nat.succ_eq_add_one, mul_add_one, add_comm p]

/-- The contraction of an element of degree `p` has some degree `k` with `(-1)ᵏ = -(-1)ᵖ`, also in
the case `p = 0`, where it is zero. -/
private theorem exists_contractLeft_mem_of_parity (f : Module.Dual R M) {p : ℕ}
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^p M) :
    ∃ k, (-1 : R) ^ k = -(-1) ^ p ∧ contractLeft f x ∈ ⋀[R]^k M := by
  cases p with
  | zero =>
    rw [ExteriorAlgebra.exteriorPower, pow_zero] at hx
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hx
    exact ⟨1, by simp, by simp⟩
  | succ p => exact ⟨p, by simp [pow_succ], contractLeft_mem f hx⟩

/-- The square of the sign `(-1)ᵖ` is one. -/
private theorem neg_one_pow_mul_self_eq_one (R : Type) [CommRing R] (p : ℕ) :
    (-1 : R) ^ p * (-1) ^ p = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- If `(-1) ^ k = -(-1) ^ p`, then `(-1) ^ (k * q)` differs from `(-1) ^ (p * q)` by the sign
`(-1) ^ q`. -/
private theorem neg_one_pow_mul_of_parity {p k : ℕ} (hk : (-1 : R) ^ k = -(-1) ^ p) (q : ℕ) :
    (-1 : R) ^ (k * q) = (-1) ^ q * (-1) ^ (p * q) := by
  rw [pow_mul, hk, neg_pow, ← pow_mul]

end Exterior

variable {R : Type} [CommRing R] {n : ℕ}

/-- Contraction of the exterior algebra of `Rⁿ` with the `i`-th coordinate. -/
def lower (i : Fin n) : ExteriorAlgebra R (Fin n → R) →ₗ[R] ExteriorAlgebra R (Fin n → R) :=
  contractLeft (LinearMap.proj i)

/-- The bracket `{x, y} = ∑ Bᵢⱼ (-1)ᵖ⁻¹ (eᵢ* ⌟ x) ∧ (eⱼ* ⌟ y)` for `x` of degree `p`. The sign is
written with the grading involution, so the formula defines a bilinear map on the whole exterior
algebra. -/
def bigBracket (B : Matrix (Fin n) (Fin n) R) :
    ExteriorAlgebra R (Fin n → R) →ₗ[R] ExteriorAlgebra R (Fin n → R) →ₗ[R]
      ExteriorAlgebra R (Fin n → R) :=
  ∑ i, ∑ j, B i j • (LinearMap.mul R (ExteriorAlgebra R (Fin n → R))).compl₁₂
    (involute.toLinearMap ∘ₗ lower i) (lower j)

theorem bigBracket_apply (B : Matrix (Fin n) (Fin n) R) (x y : ExteriorAlgebra R (Fin n → R)) :
    bigBracket B x y = ∑ i, ∑ j, B i j • (involute (lower i x) * lower j y) := by
  simp [bigBracket, LinearMap.sum_apply]

/-- The contraction with a covector is a combination of the contractions with the coordinates. -/
private theorem contractLeft_covector_eq_sum (g : Fin n → R) (x : ExteriorAlgebra R (Fin n → R)) :
    contractLeft (covector g) x = ∑ i, g i • lower i x := by
  have h : covector g = ∑ i, g i • LinearMap.proj i := by
    ext v
    simp [mul_comm]
  simp [h, lower]

/-- The bracket as a sum over the rows of the matrix. -/
private theorem bigBracket_eq_sum_row (B : Matrix (Fin n) (Fin n) R)
    (x y : ExteriorAlgebra R (Fin n → R)) :
    bigBracket B x y = ∑ i, involute (lower i x) * contractLeft (covector (B.row i)) y := by
  simp [bigBracket_apply, contractLeft_covector_eq_sum, Finset.mul_sum]

/-- The bracket of a product of `p + 1` vectors `uᵢ` and a product of `q + 1` vectors `vⱼ` is the
sum over `i` and `j` of `(-1)ᵖ⁺ⁱ⁺ʲ B(uᵢ, vⱼ)` times the product of the remaining `u` and the
remaining `v`, in this order. The indices start at zero. -/
theorem bigBracket_ιMulti (B : Matrix (Fin n) (Fin n) R) {p q : ℕ} (u : Fin (p + 1) → Fin n → R)
    (v : Fin (q + 1) → Fin n → R) :
    bigBracket B (ExteriorAlgebra.ιMulti R (p + 1) u) (ExteriorAlgebra.ιMulti R (q + 1) v) =
      ∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
        ((-1) ^ (p + i + j : ℕ) * (u i ⬝ᵥ B *ᵥ v j)) •
          (ExteriorAlgebra.ιMulti R p (i.removeNth u) *
            ExteriorAlgebra.ιMulti R q (j.removeNth v)) := by
  have h (w : Fin p → Fin n → R) : involute (ExteriorAlgebra.ιMulti R p w) =
      (-1 : R) ^ p • ExteriorAlgebra.ιMulti R p w :=
    involute_of_mem_exteriorPower (ExteriorAlgebra.ιMulti_range R p ⟨w, rfl⟩)
  simp only [bigBracket_eq_sum_row, lower, contractLeft_ιMulti, map_sum, map_smul, h,
    Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  -- it remains to compare the coefficients of one product
  simp only [smul_smul, smul_mul_smul_comm, ← Finset.sum_smul]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, covector_apply, LinearMap.proj_apply,
    Matrix.row_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- The bracket with a vector `v` is the contraction with the covector `B(v, ·)`. -/
theorem bigBracket_ι (B : Matrix (Fin n) (Fin n) R) (v : Fin n → R)
    (y : ExteriorAlgebra R (Fin n → R)) :
    bigBracket B (ExteriorAlgebra.ι R v) y = contractLeft (covector (v ᵥ* B)) y := by
  rw [bigBracket_apply, contractLeft_covector_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [lower, Matrix.vecMul, dotProduct, Finset.sum_smul, ← Algebra.smul_def, smul_smul, mul_comm]

/-- The bracket with a vector `w` on the right is, up to the sign given by the grading involution,
the contraction with the covector `B(·, w)`. -/
theorem bigBracket_ι_right (B : Matrix (Fin n) (Fin n) R) (x : ExteriorAlgebra R (Fin n → R))
    (w : Fin n → R) :
    bigBracket B x (ExteriorAlgebra.ι R w) = involute (contractLeft (covector (B *ᵥ w)) x) := by
  rw [bigBracket_eq_sum_row, contractLeft_covector_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [contractLeft_ι, map_smul, ← Algebra.commutes, ← Algebra.smul_def]
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- The grading involution is an automorphism of the bracket. -/
theorem involute_bigBracket (B : Matrix (Fin n) (Fin n) R) (x y : ExteriorAlgebra R (Fin n → R)) :
    involute (bigBracket B x y) = bigBracket B (involute x) (involute y) := by
  simp [bigBracket_apply, lower, contractLeft_involute]

/-- The bracket lowers the exterior degree by two. -/
theorem bigBracket_mem (B : Matrix (Fin n) (Fin n) R) {p q : ℕ}
    {x y : ExteriorAlgebra R (Fin n → R)} (hx : x ∈ ⋀[R]^(p + 1) (Fin n → R))
    (hy : y ∈ ⋀[R]^(q + 1) (Fin n → R)) : bigBracket B x y ∈ ⋀[R]^(p + q) (Fin n → R) := by
  rw [bigBracket_apply]
  refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ Submodule.smul_mem _ _ ?_
  have h : lower i x ∈ ⋀[R]^p (Fin n → R) := contractLeft_mem _ hx
  rw [involute_of_mem_exteriorPower h]
  exact SetLike.mul_mem_graded (Submodule.smul_mem _ _ h) (contractLeft_mem _ hy)

/-- The bracket is graded skew. -/
theorem bigBracket_skew {B : Matrix (Fin n) (Fin n) R} (sym : B.IsSymm) {p q : ℕ}
    {x y : ExteriorAlgebra R (Fin n → R)} (hx : x ∈ ⋀[R]^p (Fin n → R))
    (hy : y ∈ ⋀[R]^q (Fin n → R)) :
    bigBracket B y x = -((-1 : R) ^ (p * q) • bigBracket B x y) := by
  rw [bigBracket_apply, bigBracket_apply, Finset.sum_comm, Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨k, hk, hxk⟩ := exists_contractLeft_mem_of_parity (LinearMap.proj i) hx
  obtain ⟨l, hl, hyl⟩ := exists_contractLeft_mem_of_parity (LinearMap.proj j) hy
  rw [sym.apply i j, lower, lower, involute_of_mem_exteriorPower hyl,
    involute_of_mem_exteriorPower hxk, smul_mul_assoc, smul_mul_assoc,
    mul_comm_of_mem_exteriorPower hyl hxk, neg_one_pow_mul_of_parity hl, mul_comm q k,
    neg_one_pow_mul_of_parity hk, hl]
  match_scalars
  linear_combination
    (-(B i j) * (-1) ^ k * (-1) ^ (p * q)) * neg_one_pow_mul_self_eq_one R q

/-- The contraction with a covector is a graded derivation of the bracket. -/
theorem contractLeft_bigBracket (B : Matrix (Fin n) (Fin n) R) (f : Module.Dual R (Fin n → R))
    {p : ℕ} {x : ExteriorAlgebra R (Fin n → R)} (hx : x ∈ ⋀[R]^p (Fin n → R))
    (y : ExteriorAlgebra R (Fin n → R)) :
    contractLeft f (bigBracket B x y) =
      bigBracket B (contractLeft f x) y + (-1 : R) ^ p • bigBracket B x (contractLeft f y) := by
  rw [← LinearMap.smul_apply, ← map_smul, ← involute_of_mem_exteriorPower hx]
  simp only [bigBracket_apply, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [contractLeft_mul, contractLeft_involute, lower, lower, contractLeft_comm f,
    contractLeft_comm f, contractLeft_involute]
  simp

/-- The bracket with an element of degree `p` is a graded derivation of the exterior product. -/
theorem bigBracket_mul_right (B : Matrix (Fin n) (Fin n) R) {p q : ℕ}
    {x y : ExteriorAlgebra R (Fin n → R)} (hx : x ∈ ⋀[R]^p (Fin n → R))
    (hy : y ∈ ⋀[R]^q (Fin n → R)) (z : ExteriorAlgebra R (Fin n → R)) :
    bigBracket B x (y * z) =
      bigBracket B x y * z + (-1 : R) ^ (p * q) • (y * bigBracket B x z) := by
  simp only [bigBracket_eq_sum_row, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨k, hk, hxk⟩ := exists_contractLeft_mem_of_parity (LinearMap.proj i) hx
  have h : involute (lower i x) * involute y = (-1 : R) ^ (p * q) • (y * involute (lower i x)) := by
    rw [lower, ← map_mul, mul_comm_of_mem_exteriorPower hxk hy, map_smul, map_mul,
      involute_of_mem_exteriorPower hy, neg_one_pow_mul_of_parity hk, smul_mul_assoc, smul_smul]
    congr 1
    linear_combination (-1) ^ (p * q) * neg_one_pow_mul_self_eq_one R q
  rw [contractLeft_mul, mul_add, ← mul_assoc, ← mul_assoc, h, smul_mul_assoc, mul_assoc y]

/-- The derivation rule for the product of a vector and an exterior element, with an arbitrary
element on the left. -/
private theorem bigBracket_ι_mul (B : Matrix (Fin n) (Fin n) R)
    (x z : ExteriorAlgebra R (Fin n → R)) (w : Fin n → R) :
    bigBracket B x (ExteriorAlgebra.ι R w * z) =
      bigBracket B x (ExteriorAlgebra.ι R w) * z +
        ExteriorAlgebra.ι R w * bigBracket B (involute x) z := by
  simp only [bigBracket_eq_sum_row, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [contractLeft_mul, mul_add, ← mul_assoc, ← mul_assoc, involute_ι, mul_neg,
    mul_ι_eq_ι_mul_involute, lower, contractLeft_involute, involute_involute, map_neg,
    involute_involute, neg_mul, neg_mul, mul_neg, mul_assoc (ExteriorAlgebra.ι R w)]

/-- The graded Jacobi identity if the third element is a vector. -/
private theorem bigBracket_jacobi_ι {B : Matrix (Fin n) (Fin n) R} (sym : B.IsSymm) {p q : ℕ}
    {x y : ExteriorAlgebra R (Fin n → R)} (hx : x ∈ ⋀[R]^p (Fin n → R))
    (hy : y ∈ ⋀[R]^q (Fin n → R)) (w : Fin n → R) :
    bigBracket B x (bigBracket B y (ExteriorAlgebra.ι R w)) =
      bigBracket B (bigBracket B x y) (ExteriorAlgebra.ι R w) +
        (-1 : R) ^ (p * q) • bigBracket B y (bigBracket B x (ExteriorAlgebra.ι R w)) := by
  obtain ⟨k, hk, hxk⟩ := exists_contractLeft_mem_of_parity (covector (B *ᵥ w)) hx
  obtain ⟨l, hl, hyl⟩ := exists_contractLeft_mem_of_parity (covector (B *ᵥ w)) hy
  simp only [bigBracket_ι_right, contractLeft_bigBracket B _ hx, map_add, map_smul,
    involute_bigBracket, involute_of_mem_exteriorPower hx, involute_of_mem_exteriorPower hy,
    involute_of_mem_exteriorPower hxk, involute_of_mem_exteriorPower hyl, LinearMap.smul_apply,
    bigBracket_skew sym hxk hy, neg_one_pow_mul_of_parity hk]
  match_scalars
  · linear_combination (-(-1) ^ l) * neg_one_pow_mul_self_eq_one R p
  · linear_combination (-1) ^ k * (-1) ^ q * neg_one_pow_mul_self_eq_one R (p * q)

/-- The iterated bracket `{x, {y, w ∧ z}}` for a vector `w`, expanded with the derivation rule. -/
private theorem bigBracket_bigBracket_ι_mul (B : Matrix (Fin n) (Fin n) R) {p q : ℕ}
    {x y : ExteriorAlgebra R (Fin n → R)} (hx : x ∈ ⋀[R]^p (Fin n → R))
    (hy : y ∈ ⋀[R]^q (Fin n → R)) (z : ExteriorAlgebra R (Fin n → R)) (w : Fin n → R) :
    bigBracket B x (bigBracket B y (ExteriorAlgebra.ι R w * z)) =
      bigBracket B x (bigBracket B y (ExteriorAlgebra.ι R w)) * z +
        ((-1 : R) ^ p * (-1) ^ (p * q)) •
          (bigBracket B y (ExteriorAlgebra.ι R w) * bigBracket B x z) +
        (-1 : R) ^ q • (bigBracket B x (ExteriorAlgebra.ι R w) * bigBracket B y z) +
        ((-1 : R) ^ p * (-1) ^ q) •
          (ExteriorAlgebra.ι R w * bigBracket B x (bigBracket B y z)) := by
  obtain ⟨l, hl, hyl⟩ := exists_contractLeft_mem_of_parity (covector (B *ᵥ w)) hy
  have h : bigBracket B y (ExteriorAlgebra.ι R w) ∈ ⋀[R]^l (Fin n → R) := by
    rw [bigBracket_ι_right, involute_of_mem_exteriorPower hyl]
    exact Submodule.smul_mem _ _ hyl
  rw [bigBracket_ι_mul, involute_of_mem_exteriorPower hy, map_add, bigBracket_mul_right B hx h,
    mul_comm p l, neg_one_pow_mul_of_parity hl, mul_comm q p, map_smul, LinearMap.smul_apply,
    mul_smul_comm, map_smul, bigBracket_ι_mul, involute_of_mem_exteriorPower hx, map_smul,
    LinearMap.smul_apply, mul_smul_comm]
  module

/-- The graded Jacobi identity. -/
theorem bigBracket_jacobi {B : Matrix (Fin n) (Fin n) R} (sym : B.IsSymm) {p q : ℕ}
    {x y : ExteriorAlgebra R (Fin n → R)} (hx : x ∈ ⋀[R]^p (Fin n → R))
    (hy : y ∈ ⋀[R]^q (Fin n → R)) (z : ExteriorAlgebra R (Fin n → R)) :
    bigBracket B x (bigBracket B y z) =
      bigBracket B (bigBracket B x y) z +
        (-1 : R) ^ (p * q) • bigBracket B y (bigBracket B x z) := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r => simp [bigBracket_apply, lower]
  | add z₁ z₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂, smul_add]
    abel
  | ι_mul z w h =>
    rw [bigBracket_bigBracket_ι_mul B hx hy, bigBracket_bigBracket_ι_mul B hy hx, bigBracket_ι_mul,
      involute_bigBracket, involute_of_mem_exteriorPower hx, involute_of_mem_exteriorPower hy,
      bigBracket_jacobi_ι sym hx hy, h, mul_comm q p]
    simp only [map_smul, LinearMap.smul_apply, mul_smul_comm, smul_mul_assoc, add_mul, mul_add]
    linear_combination (norm := module) (-(-1 : R) ^ q * neg_one_pow_mul_self_eq_one R (p * q)) •
      (bigBracket B x (ExteriorAlgebra.ι R w) * bigBracket B y z)

end Resolution
