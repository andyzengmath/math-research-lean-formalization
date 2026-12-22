module

public import Submersion.Factorization.GramJets.Drop

/-!
# Uniform square-root stability of one elimination step

Both matrices use the same pivot. Keeping the column ratios below two
gives a residual error at most nine times the input error and a normalized
column error at most six times its square root.
-/

@[expose] public section

noncomputable section

namespace Submersion.Factorization.GramJets

open Submersion.Interval

variable {p n : ℕ} {k : Fin p} {A B : Mat p p} {Q R : Mat p n} {d K : ℝ}

def Error (d : ℝ) (A B : Mat p p) : Prop := ∀ i j, |A i j - B i j| ≤ d^2

def Good (k : Fin p) (A : Mat p p) : Prop :=
  0 < A k k ∧ ∀ i, |A i k| < 2 * A k k

theorem Good.ratio_le (h : Good k A) (i) : |ratio A k i| ≤ 2 := by
  rw [ratio, abs_div, abs_of_pos h.1, div_le_iff₀ h.1]
  exact (h.2 i).le

theorem Good.weight_le (h : Good k A) (i) : |weight A k i| ≤ 2 * √(A k k) := by
  have l := Real.sqrt_pos_of_pos h.1
  rw [weight, abs_div, abs_of_pos l, div_le_iff₀ l, mul_assoc, Real.mul_self_sqrt h.1.le]
  exact (h.2 i).le

theorem square_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 0 ≤ d)
    (h : |x^2-y^2| ≤ d^2) : |x-y| ≤ d := by
  apply le_of_sq_le_sq _ hd
  rw [sq_abs]
  rcases le_total x y with e | e
  · nlinarith [(abs_le.mp h).1]
  nlinarith [(abs_le.mp h).2]

theorem normalize_gap {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 0 ≤ d)
    (hu : |u| ≤ 2*x) (hv : |v| ≤ 2*y) (s : |x^2-y^2| ≤ d^2)
    (h : |x*u-y*v| ≤ d^2) : |u-v| ≤ 6*d := by
  have t := square_gap hx hy hd s
  have l := (abs_le.mp t).1
  rcases le_total x d with e | e
  · linarith [abs_sub u v]
  apply (mul_le_mul_iff_of_pos_left hx).mp
  rw [← abs_of_pos hx, ← abs_mul, show |x| = x from abs_of_pos hx,
    show x*(u-v) = (x*u-y*v) - (x-y)*v by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have est := mul_le_mul t hv (abs_nonneg _) hd
  nlinarith

theorem weight_gap (a : Good k A) (b : Good k B) (hd : 0 ≤ d) (e : Error d A B) (i) :
    |weight A k i - weight B k i| ≤ 6*d := by
  have x := Real.sqrt_pos_of_pos a.1
  have y := Real.sqrt_pos_of_pos b.1
  apply normalize_gap x y hd (a.weight_le _) (b.weight_le _)
  · rw [Real.sq_sqrt a.1.le, Real.sq_sqrt b.1.le]
    exact e k k
  rw [weight, weight, mul_div_cancel₀ _ x.ne', mul_div_cancel₀ _ y.ne']
  exact e i k

theorem Error.residual_le (e : Error d A B) (a : Good k A) (b : Good k B) :
    Error (3*d) (residual A k) (residual B k) := by
  intro i j
  let u := ratio A k i
  let v := ratio B k j
  have l : A k k * u = A i k := mul_div_cancel₀ _ a.1.ne'
  have r : B k k * v = B j k := mul_div_cancel₀ _ b.1.ne'
  have eq : residual A k i j - residual B k i j =
      ((A i j-B i j) - (A i k-B i k)*v) -
        (u*(A j k-B j k) - u*v*(A k k-B k k)) := by
    rw [residual, residual, mul_comm (weight A k i), weight_product a.1, weight_product b.1]
    change A i j - A j k * u - (B i j - B i k * v) = _
    rw [← l, ← r]
    ring
  have hu : |u| ≤ 2 := a.ratio_le i
  have hv : |v| ≤ 2 := b.ratio_le j
  rw [eq]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_sub _ _) (abs_sub _ _)).trans
  simp only [abs_mul]
  have de := sq_nonneg d
  have l1 := mul_le_mul (e i k) hv (abs_nonneg _) de
  have l2 := mul_le_mul hu (e j k) (abs_nonneg _) (by norm_num)
  have l3 := mul_le_mul (mul_le_mul hu hv (abs_nonneg _) (by norm_num))
    (e k k) (abs_nonneg _) (by norm_num)
  linarith only [e i j, l1, l2, l3]

theorem rebuild_le (a : Good k A) (b : Good k (gram Q)) (hd : 0 ≤ d)
    (e : Error d A (gram Q)) (r : ∀ i j, |R i j - shrink Q k i j| ≤ K*(3*d)) :
    ∀ i j, |rebuild A Q R k i j - Q i j| ≤ (3*K+6)*d := by
  intro i j
  have eq : rebuild A Q R k i j - Q i j = R i j - shrink Q k i j +
      (weight A k i - weight (gram Q) k i) * direction Q k j := by
    simp only [rebuild, shrink, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have l := mul_le_mul (weight_gap a b hd e i) (direction_le b.1 j)
    (abs_nonneg _) (by positivity)
  nlinarith only [r i j, l]

end Submersion.Factorization.GramJets
