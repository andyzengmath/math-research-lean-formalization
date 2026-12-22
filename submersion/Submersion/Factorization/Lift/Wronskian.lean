module

public import Submersion.Factorization.Lift.Polar

/-!
# Angular velocities via two-entry Wronskians

The Wronskians use only entries and their derivatives. This lets us make
the choice of large amplitude before choosing an orientation.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Lift

variable {p q : ℕ} {δ x : ℝ} {F : Fin p → Fin q → ℝ → ℝ}

def wr (F : Fin p → Fin q → ℝ → ℝ) (i j l) (x : ℝ) :=
  F i j x * vel F i l x - F i l x * vel F i j x

/-- The right unit vector can be multiplied by the larger amplitude. -/
def Slow (F : Fin p → Fin q → ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ i j l, mag (vel F) x * |wr F i j l x| ≤ 200 * count p q * mag F x ^ 2

theorem vel_smooth (c : RankOneCurve δ F) (i j) :
    ContDiffOn ℝ ∞ (vel F i j) (Ioo (-δ) δ) :=
  (c.smooth i j).deriv_of_isOpen isOpen_Ioo (by simp)

theorem dh {a b : ℝ} {f : ℝ → ℝ} (h : ContDiffOn ℝ ∞ f (Ioo a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt f (deriv f x) x :=
  ((h.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt

theorem df (c : RankOneCurve δ F) (hx : x ∈ Ioo 0 δ) (i j) :
    HasDerivAt (F i j) (vel F i j x) x := dh (c.smooth i j) (on_tail c hx)

theorem dv (c : RankOneCurve δ F) (hx : x ∈ Ioo 0 δ) (i j) :
    HasDerivAt (vel F i j) (vel (vel F) i j x) x := dh (vel_smooth c i j) (on_tail c hx)

theorem wr_deriv (c : RankOneCurve δ F) (hx : x ∈ Ioo 0 δ) (i j l) :
    HasDerivAt (wr F i j l)
      (F i j x * vel (vel F) i l x - F i l x * vel (vel F) i j x) x := by
  convert ((df c hx i j).fun_mul (dv c hx i l)).fun_sub
    ((df c hx i l).fun_mul (dv c hx i j)) using 1
  · rfl
  · ring

theorem abs_det {a b c d r t : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r)
    (hc : |c| ≤ t) (hd : |d| ≤ t) : |a * d - b * c| ≤ 2 * r * t := by
  have hr := (abs_nonneg _).trans ha
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith [mul_le_mul ha hd (abs_nonneg d) hr, mul_le_mul hb hc (abs_nonneg c) hr]

theorem wr_bound (F : Fin p → Fin q → ℝ → ℝ) (x i j l) :
    |wr F i j l x| ≤ 2 * mag F x * mag (vel F) x :=
  abs_det (entry_le _ _ _ _) (entry_le _ _ _ _) (entry_le _ _ _ _) (entry_le _ _ _ _)

theorem slow_small {x : ℝ} (h : mag (vel F) x ^ 2 ≤ 100 * count p q * mag F x) :
    Slow F x := by
  intro i j l
  refine (mul_le_mul_of_nonneg_left (wr_bound F x i j l) (mag_nonneg _ _)).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left h (mag_nonneg F x)]

theorem unit_deriv {m : Fin q → ℝ → ℝ} (s : ∀ j, ContDiffOn ℝ ∞ (m j) (Ioo 0 δ))
    (u : ∀ y ∈ Ioo 0 δ, ∑ j, m j y ^ 2 = 1) (hx : x ∈ Ioo 0 δ) :
    ∑ j, m j x * deriv (m j) x = 0 := by
  have d : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) (∑ j, (2 : ℝ) * m j x * deriv (m j) x) x := by
    have der := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (dh (s j) hx).fun_pow 2
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at der
    apply der.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (u y hy).symm
  have eq := d.unique (hasDerivAt_const x (1 : ℝ))
  simp only [mul_assoc, ← Finset.mul_sum] at eq
  exact (mul_eq_zero.mp eq).resolve_left (by norm_num)

variable {n : Fin p → ℝ → ℝ} {m : Fin q → ℝ → ℝ}

theorem Polar.wr_eq (a : Polar F δ n m) (hx : x ∈ Ioo 0 δ) (i j l) :
    wr F i j l x = (mag F x * n i x) ^ 2 *
      (m j x * deriv (m l) x - m l x * deriv (m j) x) := by
  have h (k) : vel F i k x =
      (deriv (mag F) x * n i x + mag F x * deriv (n i) x) * m k x +
      mag F x * n i x * deriv (m k) x := by
    apply (df a.curve hx i k).unique
    apply (((dh (mag_smooth a.curve) hx).fun_mul (dh (a.left i) hx)).fun_mul
      (dh (a.right k) hx)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact a.split y hy i k
  rw [wr, h, h, a.split x hx, a.split x hx]
  ring

theorem Polar.angular (a : Polar F δ n m) (hx : x ∈ Ioo 0 δ) (l) :
    ∑ i, ∑ j, m j x * wr F i j l x = mag F x ^ 2 * deriv (m l) x := by
  have inner (i) : ∑ j, m j x * wr F i j l x =
      (mag F x * n i x) ^ 2 * deriv (m l) x := by
    calc
      _ = ∑ j, ((mag F x * n i x) ^ 2 * deriv (m l) x * m j x ^ 2 -
          (mag F x * n i x) ^ 2 * m l x * (m j x * deriv (m j) x)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [a.wr_eq hx]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          a.right_unit x hx, unit_deriv a.right a.right_unit hx]
        ring
  simp only [inner, mul_pow, ← Finset.sum_mul, ← Finset.mul_sum, a.left_unit x hx, mul_one]

theorem Polar.cost (a : Polar F δ n m) (hx : x ∈ Ioo 0 δ) (l) {r b : ℝ} (hr : 0 ≤ r)
    (h : ∀ i j, r * |wr F i j l x| ≤ b) :
    mag F x ^ 2 * (r * |deriv (m l) x|) ≤ count p q * b := by
  calc
    _ = |r * ∑ i, ∑ j, m j x * wr F i j l x| := by
      rw [a.angular hx, abs_mul, abs_of_nonneg hr, abs_mul, abs_of_nonneg (sq_nonneg (mag F x))]
      ring
    _ ≤ _ := by
      simp only [Finset.mul_sum]
      apply sum_bound
      intro i j
      rw [abs_mul, abs_of_nonneg hr, abs_mul]
      apply le_trans _ (h i j)
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (abs_nonneg _) (unit_bound (a.right_unit x hx) j)) hr

theorem Polar.general (a : Polar F δ n m) (hx : x ∈ Ioo 0 δ) (l) :
    mag F x * |deriv (m l) x| ≤ 2 * count p q * mag (vel F) x := by
  apply (mul_le_mul_iff_of_pos_left (mag_pos a.curve hx)).mp
  have e := a.cost hx l zero_le_one
    (fun i j ↦ (one_mul _).le.trans (wr_bound F x i j l))
  linarith only [e]

theorem Polar.slow (a : Polar F δ n m) (hx : x ∈ Ioo 0 δ) (h : Slow F x) (l) :
    mag (vel F) x * |deriv (m l) x| ≤ 200 * count p q ^ 2 := by
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos (mag_pos a.curve hx))).mp
  linarith only [a.cost hx l (mag_nonneg _ x) (fun i j ↦ h i j l)]

end Submersion.Factorization.Lift
