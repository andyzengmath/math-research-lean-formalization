module

public import Submersion.Factorization.GramJets.Polynomial

/-!
# Removing a unit direction from an approximate Gram factor

The row subtraction realizes the scalar Schur correction in the same
column space. It preserves every common orthogonal direction.
-/

@[expose] public section

noncomputable section

namespace Submersion.Factorization.GramJets

open Submersion.Interval

variable {p n : ℕ} {A : Mat p p} {Q R : Mat p n} {k : Fin p}

def weight (A : Mat p p) (k i : Fin p) := A i k / √(A k k)

def ratio (A : Mat p p) (k i : Fin p) := A i k / A k k

def residual (A : Mat p p) (k : Fin p) : Mat p p :=
  fun i j ↦ A i j - weight A k i * weight A k j

def direction (Q : Mat p n) (k : Fin p) : Fin n → ℝ :=
  (√(gram Q k k))⁻¹ • Q k

def shrink (Q : Mat p n) (k : Fin p) : Mat p n :=
  fun i ↦ Q i - weight (gram Q) k i • direction Q k

def rebuild (A : Mat p p) (Q R : Mat p n) (k : Fin p) : Mat p n :=
  fun i ↦ R i + weight A k i • direction Q k

def Normal (Q : Mat p n) (v : Fin n → ℝ) : Prop := ∀ i, Q i ⬝ᵥ v = 0

theorem weight_product (h : 0 < A k k) (i j) :
    weight A k i * weight A k j = A i k * ratio A k j := by
  rw [weight, weight, ratio, div_mul_div_comm, Real.mul_self_sqrt h.le, mul_div_assoc]

theorem direction_inner (Q : Mat p n) (k i) :
    Q i ⬝ᵥ direction Q k = weight (gram Q) k i := by
  rw [direction, dotProduct_smul, smul_eq_mul, inv_mul_eq_div]
  rfl

theorem direction_unit (h : 0 < gram Q k k) : direction Q k ⬝ᵥ direction Q k = 1 := by
  conv_lhs => lhs; rw [direction]
  rw [smul_dotProduct, direction_inner, weight, smul_eq_mul, inv_mul_eq_div, div_div,
    Real.mul_self_sqrt h.le, div_self h.ne']

theorem direction_le (h : 0 < gram Q k k) (j) : |direction Q k j| ≤ 1 := by
  have e := direction_unit h
  have l : (direction Q k j)^2 ≤ 1 := by
    rw [← e, dotProduct]
    simpa only [sq] using Finset.single_le_sum
      (f := fun i ↦ (direction Q k i)^2) (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
  exact le_of_sq_le_sq (by rwa [sq_abs, one_pow]) zero_le_one

theorem shrink_normal (h : 0 < gram Q k k) : Normal (shrink Q k) (direction Q k) := by
  intro i
  rw [shrink, sub_dotProduct, smul_dotProduct, direction_inner, direction_unit h,
    smul_eq_mul, mul_one, sub_self]

theorem Normal.shrink_of {v : Fin n → ℝ} (h : Normal Q v) (k) : Normal (shrink Q k) v := by
  intro i
  simp only [shrink, direction, sub_dotProduct, smul_dotProduct, h i, h k, smul_zero, sub_zero]

theorem Normal.rebuild_of {v : Fin n → ℝ} (l : Normal Q v) (r : Normal R v) (A k) :
    Normal (rebuild A Q R k) v := by
  intro i
  simp only [rebuild, direction, add_dotProduct, smul_dotProduct, r i, l k, smul_zero, add_zero]

theorem gram_shrink (h : 0 < gram Q k k) :
    gram (shrink Q k) = residual (gram Q) k := by
  funext i j
  change shrink Q k i ⬝ᵥ shrink Q k j = _
  rw [shrink, sub_dotProduct, smul_dotProduct, dotProduct_comm (direction Q k) (shrink Q k j),
    shrink_normal h j, smul_zero, sub_zero, shrink, dotProduct_sub, dotProduct_smul,
    direction_inner, smul_eq_mul, mul_comm]
  rfl

theorem gram_rebuild (h : 0 < gram Q k k) (r : Normal R (direction Q k))
    (eq : gram R = residual A k) : gram (rebuild A Q R k) = A := by
  funext i j
  have g : R i ⬝ᵥ R j = residual A k i j := congrFun (congrFun eq i) j
  change rebuild A Q R k i ⬝ᵥ rebuild A Q R k j = _
  simp only [rebuild, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    r i, dotProduct_comm (direction Q k) (R j), r j, direction_unit h, smul_eq_mul]
  rw [g, residual]
  ring

theorem gram_positive (Q : Mat p n) : PSD (gram Q) := by
  have e : Matrix.of (gram Q) = Matrix.of Q * (Matrix.of Q).conjTranspose := by
    ext i j
    simp [gram, Matrix.mul_apply]
  rw [PSD, e]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem residual_positive (h : PSD A) (pos : 0 < A k k) : PSD (residual A k) := by
  have d : Diagonal 0 (fun _ ↦ A) := fun i ↦
    ⟨Polynomial.C (A i i), by simp, by simp⟩
  obtain ⟨P, _, eq⟩ := fixed_width (M := fun _ ↦ A)
    (fun i j ↦ Scalar.const (A i j)) (fun _ ↦ h) d
  have e := eq 0
  rw [← e] at pos ⊢
  rw [← gram_shrink pos]
  exact gram_positive _

end Submersion.Factorization.GramJets
