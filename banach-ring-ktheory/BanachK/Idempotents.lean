module

public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Tactic.LinearCombination

/-!
# Idempotents in complete normed rings

* For idempotents `p` and `q`, the element `z = q x p + (1 - q) x (1 - p)` satisfies `z p = q z`
  (`intertwiner_mul`). It follows that `p` and `q` are conjugate if
  `2 ‖q‖ ‖p - q‖ + ‖p - q‖² < 1` (`isConj_of_near`).
* An element `a` with `‖a² - a‖ < 1 / 4` can be corrected to an idempotent. With `t = a² - a` and
  `cₙ = (-1)ⁿ C(2n-1, n-1)`, the element `a + (2a - 1) ∑_{n ≥ 1} cₙ tⁿ` is idempotent
  (`isIdempotentElem_lift`), and its distance from `a` is at most
  `‖2a - 1‖ ((1 - 4 ‖t‖)^(-1/2) - 1) / 2` (`norm_lift_sub_le`).

The coefficients are integers, so nothing is divided by `2` in the ring.
-/

@[expose] public section

namespace BanachK

universe u

section Intertwiner

variable {R : Type*} [Ring R] {p q : R}

/-- The element `q * x * p + (1 - q) * x * (1 - p)`. For idempotents `p` and `q` it intertwines `p`
and `q` (`intertwiner_mul`), and it is `x` if `x` already does so (`intertwiner_eq_self`). -/
def intertwiner (p q x : R) : R := q * x * p + (1 - q) * x * (1 - p)

theorem intertwiner_mul (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (x : R) :
    intertwiner p q x * p = q * intertwiner p q x := by
  simp only [intertwiner, add_mul, mul_add, mul_assoc, hp.eq, hp.one_sub_mul_self, mul_zero,
    ← mul_assoc q q, ← mul_assoc q (1 - q), hq.eq, hq.mul_one_sub_self, zero_mul]

theorem intertwiner_eq_self (hp : IsIdempotentElem p) {x : R} (h : x * p = q * x) :
    intertwiner p q x = x := by
  simp [intertwiner, ← h, sub_mul, mul_sub, mul_assoc, hp.eq]

theorem map_intertwiner {S : Type*} [Ring S] (f : R →+* S) (x : R) :
    f (intertwiner p q x) = intertwiner (f p) (f q) (f x) := by
  simp [intertwiner]

end Intertwiner

/-- Two nearby idempotents in a complete normed ring are conjugate. -/
theorem isConj_of_near {R : Type*} [NormedRing R] [CompleteSpace R] {p q : R}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (h : 2 * ‖q‖ * ‖p - q‖ + ‖p - q‖ ^ 2 < 1) : IsConj p q := by
  have hnorm : ‖q * (p - q) - (p - q) * q + (p - q) * (p - q)‖ < 1 := by
    calc ‖q * (p - q) - (p - q) * q + (p - q) * (p - q)‖
        ≤ ‖q * (p - q)‖ + ‖(p - q) * q‖ + ‖(p - q) * (p - q)‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ ‖q‖ * ‖p - q‖ + ‖p - q‖ * ‖q‖ + ‖p - q‖ * ‖p - q‖ := by
          gcongr <;> exact norm_mul_le _ _
      _ = 2 * ‖q‖ * ‖p - q‖ + ‖p - q‖ ^ 2 := by ring
      _ < 1 := h
  have hw : 1 - (q * (p - q) - (p - q) * q + (p - q) * (p - q)) = intertwiner q p 1 := by
    simp only [intertwiner, mul_sub, sub_mul, hp.eq, hq.eq, mul_one, one_mul]
    abel
  refine IsConj.symm ⟨Units.oneSub _ hnorm, ?_⟩
  rw [SemiconjBy, Units.val_oneSub, hw]
  exact intertwiner_mul hq hp 1

/-- A distance `η` such that `isConj_of_near` applies when `‖q‖ ≤ c` and `‖p - q‖ ≤ η`. -/
theorem exists_pos_two_mul_add_sq_lt_one (c : ℝ) : ∃ η : ℝ, 0 < η ∧ 2 * c * η + η ^ 2 < 1 := by
  have h : ContinuousAt (fun η : ℝ ↦ 2 * c * η + η ^ 2) 0 := by fun_prop
  exact (h.eventually_lt_const (by simp)).exists_gt

/-- The coefficients `(-1)ⁿ C(2n-1, n-1)` of the lifting series, for `n ≥ 1`. -/
def liftCoeff (n : ℕ) : ℤ := if n = 0 then 0 else (-1) ^ n * ((2 * n - 1).choose (n - 1) : ℤ)

/-- The lifting series `∑_{n ≥ 1} (-1)ⁿ C(2n-1, n-1) tⁿ`. -/
noncomputable def liftSeries {R : Type*} [NormedRing R] (t : R) : R :=
  ∑' n : ℕ, liftCoeff n • t ^ n

theorem neg_one_pow_mul_centralBinom (n : ℕ) :
    (-1) ^ n * (n.centralBinom : ℤ) = (if n = 0 then 1 else 0) + 2 * liftCoeff n := by
  cases n with
  | zero => simp [liftCoeff]
  | succ m =>
    have h : (m + 1).centralBinom = 2 * (2 * (m + 1) - 1).choose (m + 1 - 1) := by
      have h' : 2 * (m + 1) - 1 = m + 1 + m := by omega
      rw [h', Nat.centralBinom_eq_two_mul_choose, two_mul, ← add_assoc, Nat.add_sub_cancel,
        Nat.choose_succ_succ' (m + 1 + m) m, Nat.choose_symm_add, ← two_mul]
    rw [h, liftCoeff, ite_eq_right m.succ_ne_zero, ite_eq_right m.succ_ne_zero]
    push_cast
    ring

open PowerSeries in
/-- The coefficients of `y + y²`, where `y` is the lifting series. As a power series over `ℤ`, `y`
satisfies `(1 + 4X) y' = -(1 + 2y)`, so the derivative of `(1 + 4X) (y + y²) + X` is zero. -/
theorem liftCoeff_add_sum (n : ℕ) :
    liftCoeff (n + 1) + ∑ x ∈ Finset.antidiagonal (n + 1), liftCoeff x.1 * liftCoeff x.2 =
      -(-4) ^ n := by
  let y : ℤ⟦X⟧ := .mk liftCoeff
  have hy : (1 + 4 * X) * d⁄dX y = -(1 + 2 * y) := by
    ext (_ | n)
    · simp [y, liftCoeff, add_mul, mul_assoc, coeff_derivative, coeff_zero_X_mul,
        -coeff_zero_eq_constantCoeff]
    · have h₁ := neg_one_pow_mul_centralBinom (n + 1)
      have h₂ := neg_one_pow_mul_centralBinom (n + 2)
      have h₃ : ((n + 2) * (n + 2).centralBinom : ℤ) = 2 * (2 * n + 3) * (n + 1).centralBinom :=
        mod_cast (n + 1).succ_mul_centralBinom_succ
      simp [y, add_mul, mul_assoc, coeff_derivative] at h₁ h₂ ⊢
      grind
  have h : (1 + 4 * X) * (y + y ^ 2) = -X := by
    have h₄ : d⁄dX (4 : ℤ⟦X⟧) = 0 := derivative.map_natCast 4
    refine derivative.ext ?_ (by simp [y, liftCoeff])
    simp [h₄]
    linear_combination (1 + 2 * y) * hy
  have h' : coeff (n + 1) (y + y ^ 2) = -(-4) ^ n := by
    induction n with
    | zero => simpa [y, liftCoeff, add_mul, mul_assoc] using congrArg (coeff 1) h
    | succ n ih =>
      have := congrArg (coeff (n + 2)) h
      simp [add_mul, mul_assoc, coeff_X] at this ih ⊢
      linear_combination this - 4 * ih
  simpa [y, sq, coeff_mul] using h'

theorem abs_liftCoeff_eq (n : ℕ) : |liftCoeff n| = liftCoeff n * (-1) ^ n := by
  cases n with
  | zero => simp [liftCoeff]
  | succ m =>
    rw [liftCoeff, ite_eq_right m.succ_ne_zero, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, Nat.abs_cast, mul_right_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

theorem abs_liftCoeff_le (n : ℕ) : |liftCoeff n| ≤ 4 ^ n := by
  rw [liftCoeff]
  split_ifs
  · simp
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    exact mod_cast (Nat.choose_le_two_pow _ _).trans
      ((Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)).trans_eq (pow_mul 2 2 n))

theorem norm_liftCoeff_smul_le {R : Type*} [NormedRing R] (t : R) (n : ℕ) :
    ‖liftCoeff n • t ^ n‖ ≤ |(liftCoeff n : ℝ)| * ‖t‖ ^ n := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp [liftCoeff]
  · calc ‖liftCoeff n • t ^ n‖ ≤ ‖liftCoeff n‖ * ‖t ^ n‖ := norm_zsmul_le _ _
      _ ≤ |(liftCoeff n : ℝ)| * ‖t‖ ^ n := by
          rw [Int.norm_eq_abs]
          gcongr
          exact norm_pow_le' t hn

theorem summable_abs_liftCoeff_mul_pow {r : ℝ} (h0 : 0 ≤ r) (h : r < 1 / 4) :
    Summable fun n ↦ |(liftCoeff n : ℝ)| * r ^ n := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (r := 4 * r) (by positivity) (by linarith))
  rw [mul_pow]
  gcongr
  exact mod_cast abs_liftCoeff_le n

/-- The norms of the terms of the lifting series are summable for `‖t‖ < 1 / 4`. In a complete ring
the series therefore converges. -/
theorem summable_norm_liftCoeff_smul {R : Type*} [NormedRing R] {t : R} (h : ‖t‖ < 1 / 4) :
    Summable fun n ↦ ‖liftCoeff n • t ^ n‖ :=
  .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_liftCoeff_smul_le t)
    (summable_abs_liftCoeff_mul_pow (norm_nonneg t) h)

/-- The quadratic equation satisfied by the lifting series. -/
theorem one_add_mul_liftSeries {R : Type*} [NormedRing R] [CompleteSpace R] {t : R}
    (h : ‖t‖ < 1 / 4) :
    (1 + 4 * t) * (liftSeries t + liftSeries t * liftSeries t) = -t := by
  have hs := summable_norm_liftCoeff_smul h
  have h₁ : HasSum (fun n ↦ liftCoeff n • t ^ n) (liftSeries t) := hs.of_norm.hasSum
  have h₂ : HasSum (fun n ↦ (∑ x ∈ Finset.antidiagonal n, liftCoeff x.1 * liftCoeff x.2) • t ^ n)
      (liftSeries t * liftSeries t) := by
    change HasSum _ ((∑' n, liftCoeff n • t ^ n) * ∑' n, liftCoeff n • t ^ n)
    have h₂' := (summable_norm_sum_mul_antidiagonal_of_summable_norm hs hs).of_norm.hasSum
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs] at h₂'
    convert h₂' using 2 with n
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [smul_mul_smul_comm, ← pow_add, Finset.mem_antidiagonal.1 hx]
  have h₃ : ‖(-4 : ℤ) • t‖ < 1 := by
    calc ‖(-4 : ℤ) • t‖ ≤ ‖(-4 : ℤ)‖ * ‖t‖ := norm_zsmul_le _ _
      _ < 1 := by
          rw [Int.norm_eq_abs]
          norm_num
          linarith
  have h₄ : HasSum (fun n ↦ -(((-4 : ℤ) • t) ^ n * t)) (-((∑' n, ((-4 : ℤ) • t) ^ n) * t)) :=
    ((summable_geometric_of_norm_lt_one h₃).hasSum.mul_right t).neg
  have h₅ : liftSeries t + liftSeries t * liftSeries t = -((∑' n, ((-4 : ℤ) • t) ^ n) * t) := by
    refine (h₁.add h₂).unique ?_
    rw [← hasSum_nat_add_iff' 1]
    convert h₄ using 2 with n
    · rw [← add_smul, liftCoeff_add_sum, smul_pow, smul_mul_assoc, ← pow_succ, neg_smul]
    · simp [liftCoeff]
  have h₆ : (1 + 4 * t) * ∑' n, ((-4 : ℤ) • t) ^ n = 1 := by
    have h₇ := mul_neg_geom_series _ h₃
    have h₈ : 1 - (-4 : ℤ) • t = 1 + 4 * t := by
      rw [neg_smul, sub_neg_eq_add, zsmul_eq_mul]
      norm_cast
    rwa [h₈] at h₇
  rw [h₅, mul_neg, ← mul_assoc, h₆, one_mul]

/-- The lifting series turns an element `a` of a complete normed ring with `‖a² - a‖ < 1 / 4` into
an idempotent. -/
theorem isIdempotentElem_lift {R : Type*} [NormedRing R] [CompleteSpace R] {a : R}
    (h : ‖a * a - a‖ < 1 / 4) :
    IsIdempotentElem (a + (2 * a - 1) * liftSeries (a * a - a)) := by
  have h₁ := one_add_mul_liftSeries h
  have h₂ : Commute a (liftSeries (a * a - a)) :=
    Commute.tsum_right a fun n ↦
      ((((Commute.refl a).mul_right (.refl a)).sub_right (.refl a)).pow_right n).smul_right _
  generalize liftSeries (a * a - a) = y at h₁ h₂ ⊢
  have h₃ : y * (2 * a - 1) = (2 * a - 1) * y := by
    rw [mul_sub, sub_mul, two_mul, mul_add, add_mul, h₂.eq, mul_one, one_mul]
  have h₄ : (a + (2 * a - 1) * y) * (a + (2 * a - 1) * y) - (a + (2 * a - 1) * y) = 0 := by
    calc (a + (2 * a - 1) * y) * (a + (2 * a - 1) * y) - (a + (2 * a - 1) * y)
        = a * a - a + a * (2 * a - 1) * y + (2 * a - 1) * (y * a) +
            (2 * a - 1) * (y * (2 * a - 1)) * y - (2 * a - 1) * y := by noncomm_ring
      _ = a * a - a + (1 + 4 * (a * a - a)) * (y + y * y) := by
          rw [h₂.symm.eq, h₃]
          noncomm_ring
      _ = 0 := by rw [h₁, add_neg_cancel]
  exact sub_eq_zero.1 h₄

/-- The sum of the absolute values in the lifting series, in closed form. -/
theorem tsum_abs_liftCoeff_mul_pow {r : ℝ} (h0 : 0 ≤ r) (h : r < 1 / 4) :
    ∑' n, |(liftCoeff n : ℝ)| * r ^ n = ((√(1 - 4 * r))⁻¹ - 1) / 2 := by
  have h₁ : liftSeries (-r) = ∑' n, |(liftCoeff n : ℝ)| * r ^ n := by
    refine tsum_congr fun n ↦ ?_
    rw [← Int.cast_abs, abs_liftCoeff_eq, zsmul_eq_mul, neg_pow]
    push_cast
    ring
  have h₂ := one_add_mul_liftSeries (t := -r) (by rwa [norm_neg, Real.norm_of_nonneg h0])
  have h₃ : 0 ≤ ∑' n, |(liftCoeff n : ℝ)| * r ^ n := tsum_nonneg fun n ↦ by positivity
  rw [h₁] at h₂
  generalize ∑' n, |(liftCoeff n : ℝ)| * r ^ n = s at h₂ h₃ ⊢
  have h₄ : (1 - 4 * r) * (1 + 2 * s) ^ 2 = 1 := by linear_combination 4 * h₂
  rw [← Real.sqrt_inv, ← eq_inv_of_mul_eq_one_right h₄, Real.sqrt_sq (by positivity)]
  ring

/-- A bound for the distance between `a` and the element given by the lifting series. In a complete
ring this element is idempotent (`isIdempotentElem_lift`). -/
theorem norm_lift_sub_le {R : Type*} [NormedRing R] {a : R} (h : ‖a * a - a‖ < 1 / 4) :
    ‖a + (2 * a - 1) * liftSeries (a * a - a) - a‖ ≤
      ‖2 * a - 1‖ * (((√(1 - 4 * ‖a * a - a‖))⁻¹ - 1) / 2) := by
  rw [add_sub_cancel_left, ← tsum_abs_liftCoeff_mul_pow (norm_nonneg _) h]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact tsum_of_norm_bounded (summable_abs_liftCoeff_mul_pow (norm_nonneg _) h).hasSum
    (norm_liftCoeff_smul_le _)

/-- An element `a` of a complete normed ring with small `‖a² - a‖` is close to an idempotent. The
bound on `‖a² - a‖` depends only on the required distance and on a bound for `‖2a - 1‖`, not on the
ring. -/
theorem exists_idempotent_near (K : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ {R : Type u} [NormedRing R] [CompleteSpace R] (a : R),
      ‖2 * a - 1‖ ≤ K → ‖a * a - a‖ < ε → ∃ p : R, IsIdempotentElem p ∧ ‖p - a‖ < η := by
  have hc : ContinuousAt (fun x : ℝ ↦ max K 0 * (((√(1 - 4 * x))⁻¹ - 1) / 2)) 0 := by
    have h : √(1 - 4 * (0 : ℝ)) ≠ 0 := by simp
    fun_prop (disch := exact h)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1
    (hc.eventually_lt continuousAt_const (by simpa using hη))
  refine ⟨min δ (1 / 4), lt_min hδ (by norm_num), fun {R} _ _ a hK ha ↦ ?_⟩
  have ha' : ‖a * a - a‖ < 1 / 4 := ha.trans_le (min_le_right _ _)
  refine ⟨_, isIdempotentElem_lift ha', (norm_lift_sub_le ha').trans_lt ?_⟩
  refine lt_of_le_of_lt ?_ (hδ' (y := ‖a * a - a‖) (by simpa using ha.trans_le (min_le_left _ _)))
  refine mul_le_mul_of_nonneg_right (hK.trans (le_max_left _ _)) ?_
  rw [← tsum_abs_liftCoeff_mul_pow (norm_nonneg _) ha']
  exact tsum_nonneg fun n ↦ by positivity

end BanachK
