module

public import GlobalResolutions.Convolution
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.Basic

@[expose] public section

/-!
# Finite graded matrix coefficients

The index of a basis vector determines its integer weight. Matrix entries have
internal degree equal to the target weight minus the source weight.
-/

open CategoryTheory
open scoped Simplicial

namespace GlobalResolutions.Raw

variable {I : Type*} (R : Type*) [Ring R] (weight : I → ℤ)

/-- The homogeneous matrices of internal degree `q`. -/
def matrixGrade (q : ℤ) : AddSubgroup (Matrix I I R) where
  carrier := {A | ∀ i j, weight i - weight j ≠ q → A i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' := by
    intro A B hA hB i j hij
    rw [Matrix.add_apply, hA i j hij, hB i j hij, zero_add]
  neg_mem' := by
    intro A hA i j hij
    rw [Matrix.neg_apply, hA i j hij, neg_zero]

theorem matrixGrade_one_mem [DecidableEq I] :
    (1 : Matrix I I R) ∈ matrixGrade R weight 0 := by
  intro i j hij
  apply Matrix.one_apply_ne
  rintro rfl
  exact hij (sub_self _)

variable {R}

@[simp] theorem mem_matrixGrade {q : ℤ} {A : Matrix I I R} :
    A ∈ matrixGrade R weight q ↔ ∀ i j, weight i - weight j ≠ q → A i j = 0 := Iff.rfl

theorem matrixGrade_mul_mem [Fintype I] {q s : ℤ} {A B : Matrix I I R}
    (hA : A ∈ matrixGrade R weight q) (hB : B ∈ matrixGrade R weight s) :
    A * B ∈ matrixGrade R weight (q + s) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hik : weight i - weight k = q
  · rw [hB k j (by omega), mul_zero]
  · rw [hA i k hik, zero_mul]

/-- Projection to a single weight difference. -/
def matrixPart (q : ℤ) (A : Matrix I I R) : Matrix I I R :=
  Matrix.of fun i j => if weight i - weight j = q then A i j else 0

theorem matrixPart_mem (q : ℤ) (A : Matrix I I R) :
    matrixPart weight q A ∈ matrixGrade R weight q := by
  intro i j hij
  simp only [matrixPart, Matrix.of_apply, ite_eq_right hij]

theorem matrixPart_of_mem {s : ℤ} {A : Matrix I I R} (hA : A ∈ matrixGrade R weight s)
    (q : ℤ) : matrixPart weight q A = if s = q then A else 0 := by
  ext i j
  by_cases hij : weight i - weight j = s
  · simp [matrixPart, hij, apply_ite (fun B : Matrix I I R => B i j)]
  · simp [matrixPart, hA i j hij, apply_ite (fun B : Matrix I I R => B i j)]

/-- Every matrix is the finite sum of its homogeneous parts. -/
theorem sum_matrixPart [Fintype I] (A : Matrix I I R) :
    (∑ q ∈ Finset.univ.image (fun p : I × I => weight p.1 - weight p.2),
      matrixPart weight q A) = A := by
  ext i j
  have h : weight i - weight j ∈
      Finset.univ.image (fun p : I × I => weight p.1 - weight p.2) :=
    Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  rw [Matrix.sum_apply]
  simp only [matrixPart, Matrix.of_apply, Finset.sum_ite_eq, ite_eq_left h]

/-- If weights lie in `[lower, upper]`, the only possible shifts lie in
`[lower - upper, upper - lower]`. -/
theorem matrixGrade_eq_zero_of_interval {lower upper q : ℤ} {A : Matrix I I R}
    (h : ∀ i, lower ≤ weight i ∧ weight i ≤ upper)
    (hq : q < lower - upper ∨ upper - lower < q)
    (hA : A ∈ matrixGrade R weight q) : A = 0 := by
  ext i j
  have hi := h i
  have hj := h j
  exact hA i j (by omega)

/-- A homogeneous cochain vanishes in simplicial degrees above its total degree
plus the width of the weight interval. -/
theorem Cochain.val_eq_zero_of_matrix_interval {X : SSet} {lower upper m : ℤ}
    (h : ∀ i, lower ≤ weight i ∧ weight i ≤ upper)
    (x : Cochain X (Matrix I I R))
    (hx : ∀ (p : ℕ) σ, x.val p σ ∈ matrixGrade R weight (m - p))
    {n : ℕ} (hn : m + (upper - lower) < (n : ℤ)) (σ : X _⦋n⦌) :
    x.val n σ = 0 :=
  matrixGrade_eq_zero_of_interval weight (q := m - n) h (Or.inl (by omega)) (hx n σ)

def signedEntries (A : Matrix I I R) : Matrix I I R :=
  Matrix.of fun i j => koszul (weight i - weight j) • A i j

theorem signedEntries_involutive :
    Function.Involutive (signedEntries (R := R) weight) := by
  intro A
  ext i j
  simp only [signedEntries, Matrix.of_apply, smul_smul, koszul_sq, one_smul]

variable [Fintype I]

variable (R) in
/-- Parity acts entrywise. The two occurrences of the intermediate weight
cancel in every summand of a matrix product. -/
def matrixSign : Matrix I I R ≃+* Matrix I I R where
  toFun := signedEntries weight
  invFun := signedEntries weight
  left_inv := signedEntries_involutive weight
  right_inv := signedEntries_involutive weight
  map_mul' := by
    intro A B
    ext i j
    simp only [signedEntries, Matrix.of_apply, Matrix.mul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← koszul_add, sub_add_sub_cancel]
  map_add' := by
    intro A B
    ext i j
    simp only [signedEntries, Matrix.of_apply, Matrix.add_apply, smul_add]

@[simp] theorem matrixSign_apply (A : Matrix I I R) (i j : I) :
    matrixSign R weight A i j = koszul (weight i - weight j) • A i j := rfl

variable (R) in
theorem matrixSign_involutive : Function.Involutive (matrixSign R weight) :=
  signedEntries_involutive weight

theorem matrixSign_of_mem {q : ℤ} {A : Matrix I I R} (hA : A ∈ matrixGrade R weight q) :
    matrixSign R weight A = koszul q • A := by
  ext i j
  rw [matrixSign_apply, Matrix.smul_apply]
  by_cases hij : weight i - weight j = q
  · rw [hij]
  · rw [hA i j hij, smul_zero, smul_zero]

/-- The largest nonnegative shift, with value zero for the empty index type. -/
def matrixWidth : ℕ :=
  Finset.univ.sup fun p : I × I => (weight p.1 - weight p.2).toNat

theorem sub_le_matrixWidth (i j : I) : weight i - weight j ≤ (matrixWidth weight : ℤ) := by
  have h : (weight i - weight j).toNat ≤ matrixWidth weight :=
    Finset.le_sup (f := fun p : I × I => (weight p.1 - weight p.2).toNat)
      (Finset.mem_univ (i, j))
  omega

theorem matrixWidth_le_of_interval {lower upper : ℤ}
    (h : ∀ i, lower ≤ weight i ∧ weight i ≤ upper) :
    matrixWidth weight ≤ (upper - lower).toNat := by
  refine Finset.sup_le fun p _ => ?_
  exact Int.toNat_le_toNat (sub_le_sub (h p.1).2 (h p.2).1)

theorem matrixGrade_below {q : ℤ} {A : Matrix I I R} (hq : q < -(matrixWidth weight : ℤ))
    (hA : A ∈ matrixGrade R weight q) : A = 0 := by
  ext i j
  have hji := sub_le_matrixWidth weight j i
  exact hA i j (by omega)

variable [DecidableEq I]

variable (R) in
/-- Install with `letI := matrixCoeff R weight` to use this grading in convolution. -/
@[instance_reducible] def matrixCoeff : Coeff (Matrix I I R) where
  grade := matrixGrade R weight
  one_mem := matrixGrade_one_mem R weight
  mul_mem := matrixGrade_mul_mem weight
  sign := matrixSign R weight
  involutive := matrixSign_involutive R weight
  sign_apply := matrixSign_of_mem weight
  width := matrixWidth weight
  below := matrixGrade_below weight

variable (R) in
@[simp] theorem matrixCoeff_width : (matrixCoeff R weight).width = matrixWidth weight := rfl

variable (R) in
@[simp] theorem matrixCoeff_grade (q : ℤ) :
    (matrixCoeff R weight).grade q = matrixGrade R weight q := rfl

variable (R) in
@[simp] theorem matrixCoeff_sign : (matrixCoeff R weight).sign = matrixSign R weight := rfl

/-- Entrywise convolution sign for a front matrix of arbitrary internal degrees. -/
theorem matrix_twist_apply (r : ℕ) (A : Matrix I I R) (i j : I) :
    letI := matrixCoeff R weight
    twist r A i j = koszul ((weight i - weight j) * r) • A i j := by
  let _ := matrixCoeff R weight
  induction r with
  | zero => simp
  | succ r ih =>
    rw [twist_add, twist, pow_one]
    change matrixSign R weight (twist r A) i j = _
    rw [matrixSign_apply, ih, smul_smul, Nat.cast_succ, mul_add, mul_one, koszul_add, mul_comm]

end GlobalResolutions.Raw
