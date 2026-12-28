module

public import Resolution.Monics.Basic
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bounded quotients by separated monics

If `P α + Q β = 0` for smooth functions and separated monics `P` and `Q`, then `α` is locally
bounded by a multiple of `|Q|`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace Resolution

/-- Among `d + 1` equally spaced points, a monic polynomial of degree `d` has a large value. -/
theorem exists_large_eval {q : Polynomial ℝ} (hq : q.Monic) (t : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ i ≤ q.natDegree, (h / 2) ^ q.natDegree ≤ |q.eval (t + i * h)| := by
  by_contra! small
  obtain ⟨d, hd⟩ : ∃ d, q.natDegree = d := ⟨_, rfl⟩
  -- the polynomial in the rescaled variable
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ,
    p = q.comp (Polynomial.C h * Polynomial.X + Polynomial.C t) := ⟨_, rfl⟩
  have degree : p.natDegree = d := by
    rw [hp, Polynomial.natDegree_comp, Polynomial.natDegree_linear hh.ne', mul_one, hd]
  have lead : p.leadingCoeff = h ^ d := by
    rw [hp, Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_linear hh.ne']; simp),
      Polynomial.leadingCoeff_linear hh.ne', hq.leadingCoeff, one_mul, hd]
  have value (k : ℕ) : p.eval (0 + k • (1 : ℝ)) = q.eval (t + k * h) := by
    rw [hp, Polynomial.eval_comp]
    congr 1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      nsmul_eq_mul]
    ring
  have key := congrFun p.fwdDiff_iter_degree_eq_factorial 0
  rw [fwdDiff_iter_eq_sum_shift, degree, lead] at key
  simp only [value] at key
  have upper : |∑ k ∈ Finset.range (d + 1),
      ((-1 : ℤ) ^ (d - k) * (d.choose k : ℤ)) • q.eval (t + k * h)| < h ^ d := by
    calc _ ≤ ∑ k ∈ Finset.range (d + 1),
          |((-1 : ℤ) ^ (d - k) * (d.choose k : ℤ)) • q.eval (t + k * h)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * |q.eval (t + k * h)| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [abs_mul]
      _ < ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * (h / 2) ^ d := by
          refine Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩ fun k hk ↦ ?_
          have le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have := small k (hd ▸ le)
          rw [hd] at this
          exact mul_lt_mul_of_pos_left this (by exact_mod_cast Nat.choose_pos le)
      _ = h ^ d := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, div_pow]
          push_cast
          field_simp
  rw [key] at upper
  have fact : (1 : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast d.factorial_pos
  have pos : 0 < h ^ d := by positivity
  have : ((h ^ d • (d.factorial : ℝ → ℝ)) 0) = h ^ d * (d.factorial : ℝ) := by
    simp
  rw [this, abs_of_pos (by positivity)] at upper
  nlinarith

/-- A monic real polynomial of degree `d` is bounded below on `[0, 1]` by the product of the
distances to `d` points of `[0, 1]`. -/
private theorem exists_prod_abs_sub_le {q : Polynomial ℝ} (hq : q.Monic) :
    ∃ a : Fin q.natDegree → ℝ, (∀ i, a i ∈ Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∏ i, |t - a i| ≤ |q.eval t| := by
  have split : (q.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
  have card : Fintype.card (Fin q.natDegree) = Fintype.card (q.map (algebraMap ℝ ℂ)).roots := by
    rw [Multiset.card_coe, ← split.natDegree_eq_card_roots, Polynomial.natDegree_map,
      Fintype.card_fin]
  let e := Fintype.equivOfCardEq card
  refine ⟨fun i ↦ projIcc 0 1 zero_le_one ((e i : ℂ)).re, fun i ↦ Subtype.coe_prop _,
    fun t ht ↦ ?_⟩
  have norm : |q.eval t| = ‖(q.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ t)‖ := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, norm_algebraMap', Real.norm_eq_abs]
  rw [norm, split.eval_eq_prod_roots_of_monic (hq.map _), ← Multiset.map_univ]
  change _ ≤ ‖∏ z : (q.map (algebraMap ℝ ℂ)).roots, (algebraMap ℝ ℂ t - (z : ℂ))‖
  rw [norm_prod, ← e.prod_comp]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  have clamp := abs_projIcc_sub_projIcc (h := zero_le_one) (c := t) (d := ((e i : ℂ)).re)
  rw [projIcc_of_mem zero_le_one ht] at clamp
  refine clamp.trans ?_
  simpa using Complex.abs_re_le_norm (algebraMap ℝ ℂ t - (e i : ℂ))

/-- The function `|x| ^ (-1 / 2)` is integrable on every interval. -/
private theorem intervalIntegrable_abs_rpow (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ |x| ^ (-(1 / 2) : ℝ)) MeasureTheory.volume a b := by
  refine intervalIntegrable_of_even (fun x ↦ by simp) fun x hx ↦ ?_
  refine (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).congr
    fun y hy ↦ ?_
  rw [uIoc_of_le hx.le] at hy
  simp only [abs_of_pos hy.1]

/-- The integral of `|s - a| ^ (-1 / 2)` over a part of `[0, 1]` is at most `4` if `a ∈ [0, 1]`. -/
private theorem integral_abs_sub_rpow_le {a t : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : ∫ s in (0 : ℝ)..t, |s - a| ^ (-(1 / 2) : ℝ) ≤ 4 := by
  have half : ∫ x in (0 : ℝ)..1, |x| ^ (-(1 / 2) : ℝ) = 2 := by
    rw [intervalIntegral.integral_congr (g := fun x ↦ x ^ (-(1 / 2) : ℝ)) fun x hx ↦ ?_,
      integral_rpow (Or.inl (by norm_num))]
    · norm_num
    · rw [uIcc_of_le zero_le_one] at hx
      simp only [abs_of_nonneg hx.1]
  have half' : ∫ x in (-1 : ℝ)..0, |x| ^ (-(1 / 2) : ℝ) = 2 := by
    have flip := intervalIntegral.integral_comp_neg (a := 0) (b := 1)
      fun x : ℝ ↦ |x| ^ (-(1 / 2) : ℝ)
    simp only [abs_neg, neg_zero, half] at flip
    exact flip.symm
  calc ∫ s in (0 : ℝ)..t, |s - a| ^ (-(1 / 2) : ℝ)
      = ∫ x in (0 - a)..(t - a), |x| ^ (-(1 / 2) : ℝ) :=
        intervalIntegral.integral_comp_sub_right (fun x ↦ |x| ^ (-(1 / 2) : ℝ)) a
    _ ≤ ∫ x in (-1 : ℝ)..1, |x| ^ (-(1 / 2) : ℝ) :=
        intervalIntegral.integral_mono_interval (by linarith [ha.2]) (by linarith [ht.1])
          (by linarith [ha.1, ht.2]) (.of_forall fun x ↦ by positivity)
          (intervalIntegrable_abs_rpow _ _)
    _ = 4 := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_abs_rpow (-1) 0)
          (intervalIntegrable_abs_rpow 0 1), half, half']
        norm_num

/-- The arithmetic-geometric mean inequality for the numbers `|t - a i| ^ (-1 / 2)` and `1`. -/
private theorem rpow_le_of_prod_le {d : ℕ} {a : Fin d → ℝ} {t y : ℝ} (ne : ∀ i, t ≠ a i)
    (h : ∏ i, |t - a i| ≤ y) : y ^ (-(1 / (2 * (d + 1))) : ℝ) ≤
      (1 + ∑ i, |t - a i| ^ (-(1 / 2) : ℝ)) / (d + 1) := by
  have pos : 0 < ∏ i, |t - a i| := Finset.prod_pos fun i _ ↦ abs_pos.mpr (sub_ne_zero.mpr (ne i))
  calc y ^ (-(1 / (2 * (d + 1))) : ℝ) ≤ (∏ i, |t - a i|) ^ (-(1 / (2 * (d + 1))) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos pos h (neg_nonpos.mpr (by positivity))
    _ = ∏ i, (|t - a i| ^ (-(1 / 2) : ℝ)) ^ (1 / (d + 1) : ℝ) := by
        rw [← Real.finsetProd_rpow _ _ fun i _ ↦ abs_nonneg _]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_mul (abs_nonneg _)]
        congr 1
        field_simp
    _ ≤ (1 + ∑ i, |t - a i| ^ (-(1 / 2) : ℝ)) / (d + 1) := by
        have mean := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin (d + 1)))
          (fun _ ↦ 1 / (d + 1)) (Fin.cons 1 fun i ↦ |t - a i| ^ (-(1 / 2) : ℝ))
          (fun _ _ ↦ by positivity) (by simp [field]) fun i _ ↦ by
            refine Fin.cases ?_ (fun j ↦ ?_) i
            · simp
            · simp only [Fin.cons_succ]
              positivity
        rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ← Finset.mul_sum] at mean
        simp only [Fin.cons_zero, Fin.cons_succ, Real.one_rpow, one_mul] at mean
        refine mean.trans_eq ?_
        ring

/-- A function on `[0, 1]` whose derivative is bounded by a small negative power of a monic
polynomial varies by a bounded amount, uniformly in the polynomial. -/
theorem abs_sub_le_of_monic {q : Polynomial ℝ} (hq : q.Monic) {f f' : ℝ → ℝ} {C : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t) (cont : ContinuousOn f' (Icc 0 1))
    (bound : ∀ t ∈ Icc (0 : ℝ) 1, q.eval t ≠ 0 →
      |f' t| ≤ C * (1 + |q.eval t| ^ (-(1 / (2 * (q.natDegree + 1))) : ℝ)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : |f t - f 0| ≤ 10 * C := by
  obtain ⟨a, mem, le⟩ := exists_prod_abs_sub_le hq
  have ne (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (out : s ∉ range a) : q.eval s ≠ 0 := by
    refine abs_pos.mp (lt_of_lt_of_le (Finset.prod_pos fun i _ ↦ ?_) (le s hs))
    exact abs_pos.mpr (sub_ne_zero.mpr fun e ↦ out ⟨i, e.symm⟩)
  have nonneg : 0 ≤ C := by
    obtain ⟨s, hs, out⟩ := (Icc_infinite zero_lt_one).exists_notMem_finite (finite_range a)
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (bound s hs (ne s hs out)))
      (by positivity)
  have sub : uIcc 0 t ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have int (i : Fin q.natDegree) : IntervalIntegrable (fun s ↦ |s - a i| ^ (-(1 / 2) : ℝ))
      MeasureTheory.volume 0 t := by
    simpa using (intervalIntegrable_abs_rpow (0 - a i) (t - a i)).comp_sub_right (a i)
  have total : IntervalIntegrable (fun s ↦ ∑ i, |s - a i| ^ (-(1 / 2) : ℝ))
      MeasureTheory.volume 0 t := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun i _ ↦ int i
  have mean := (intervalIntegrable_const (c := (1 : ℝ)).add total).div_const (q.natDegree + 1 : ℝ)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hf s (sub hs))
    (cont.mono sub).intervalIntegrable, ← Real.norm_eq_abs]
  calc ‖∫ s in (0 : ℝ)..t, f' s‖
      ≤ ∫ s in (0 : ℝ)..t,
          C * (1 + (1 + ∑ i, |s - a i| ^ (-(1 / 2) : ℝ)) / (q.natDegree + 1)) := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_
          ((intervalIntegrable_const.add mean).const_mul C)
        filter_upwards [(finite_range a).countable.ae_notMem MeasureTheory.volume] with s out hs
        have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans ht.2⟩
        refine (bound s hs' (ne s hs' out)).trans (mul_le_mul_of_nonneg_left ?_ nonneg)
        exact add_le_add_right (rpow_le_of_prod_le (fun i e ↦ out ⟨i, e.symm⟩) (le s hs')) 1
    _ = C * (t + (t + ∑ i, ∫ s in (0 : ℝ)..t, |s - a i| ^ (-(1 / 2) : ℝ)) / (q.natDegree + 1)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          intervalIntegrable_const mean, intervalIntegral.integral_div,
          intervalIntegral.integral_add intervalIntegrable_const total,
          intervalIntegral.integral_finsetSum fun i _ ↦ int i]
        simp
    _ ≤ C * (1 + (1 + ∑ _i : Fin q.natDegree, 4) / (q.natDegree + 1)) := by
        gcongr with i
        · exact ht.2
        · exact ht.2
        · exact integral_abs_sub_rpow_le (mem i) ht
    _ ≤ 10 * C := by
        rw [mul_comm 10]
        refine mul_le_mul_of_nonneg_left ?_ nonneg
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have : (1 + (q.natDegree : ℝ) * 4) / (q.natDegree + 1) ≤ 4 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        linarith

/-- Points `τ i` of the intervals `[2 * i * h, (2 * i + 1) * h]` have mutual distance at least
`h`. -/
private theorem le_abs_sub {N : ℕ} {τ : ℕ → ℝ} {h : ℝ} (hh : 0 < h)
    (mem : ∀ i ≤ N, τ i ∈ Icc (2 * i * h) ((2 * i + 1) * h)) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (ne : i ≠ j) : h ≤ |τ i - τ j| := by
  wlog lt : i < j generalizing i j
  · rw [abs_sub_comm]
    exact this hj hi ne.symm (lt_of_le_of_ne (not_lt.mp lt) ne.symm)
  have step : (i : ℝ) + 1 ≤ j := by exact_mod_cast lt
  rw [abs_sub_comm]
  refine le_trans ?_ (le_abs_self _)
  nlinarith [(mem i hi).2, (mem j hj).1]

/-- A polynomial of degree at most `N` is controlled at `0` by its values at points `τ i` of the
intervals `[2 * i * h, (2 * i + 1) * h]`. -/
private theorem abs_eval_zero_le {N : ℕ} {T : Polynomial ℝ} (deg : T.degree < (N + 1 : ℕ))
    {τ : ℕ → ℝ} {h M : ℝ} (hh : 0 < h)
    (mem : ∀ i ≤ N, τ i ∈ Icc (2 * i * h) ((2 * i + 1) * h))
    (bound : ∀ i ≤ N, |T.eval (τ i)| ≤ M) :
    |T.eval 0| ≤ (N + 1) * (2 * N + 2) ^ N * M := by
  have small {i : ℕ} (hi : i ∈ Finset.range (N + 1)) : i ≤ N :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have inj : InjOn τ (Finset.range (N + 1)) := fun i hi j hj e ↦ by
    by_contra ne
    have := le_abs_sub hh mem (small hi) (small hj) ne
    rw [e, sub_self, abs_zero] at this
    exact hh.not_ge this
  have basis {i : ℕ} (hi : i ∈ Finset.range (N + 1)) :
      |(Lagrange.basis (Finset.range (N + 1)) τ i).eval 0| ≤ (2 * N + 2) ^ N := by
    rw [Lagrange.basis, Polynomial.eval_prod, Finset.abs_prod]
    calc ∏ j ∈ (Finset.range (N + 1)).erase i, |(Lagrange.basisDivisor (τ i) (τ j)).eval 0|
        ≤ ∏ j ∈ (Finset.range (N + 1)).erase i, (2 * N + 2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j hj ↦ ?_
          obtain ⟨ne, hj⟩ := Finset.mem_erase.mp hj
          have gap := le_abs_sub hh mem (small hi) (small hj) ne.symm
          have hj' : (j : ℝ) ≤ N := by exact_mod_cast small hj
          have low := (mem j (small hj)).1
          have high := (mem j (small hj)).2
          have pos : (0 : ℝ) ≤ 2 * j * h := by positivity
          simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_sub, Polynomial.eval_X, zero_sub, abs_mul, abs_inv, abs_neg]
          rw [inv_mul_le_iff₀ (hh.trans_le gap), abs_of_nonneg (pos.trans low)]
          nlinarith
      _ = (2 * N + 2) ^ N := by
          rw [Finset.prod_const, Finset.card_erase_of_mem hi, Finset.card_range,
            Nat.add_sub_cancel]
  have value : T.eval 0 = ∑ i ∈ Finset.range (N + 1),
      T.eval (τ i) * (Lagrange.basis (Finset.range (N + 1)) τ i).eval 0 := by
    conv_lhs => rw [Lagrange.eq_interpolate (f := T) inj (by simpa using deg),
      Lagrange.interpolate_apply]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  rw [value]
  calc |∑ i ∈ Finset.range (N + 1),
        T.eval (τ i) * (Lagrange.basis (Finset.range (N + 1)) τ i).eval 0|
      ≤ ∑ i ∈ Finset.range (N + 1), M * (2 * N + 2) ^ N := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul (bound i (small hi)) (basis hi) (abs_nonneg _)
          ((abs_nonneg _).trans (bound i (small hi)))
    _ = (N + 1) * (2 * N + 2) ^ N * M := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-- In each interval `[2 * i * h, (2 * i + 1) * h]` a monic polynomial of degree `d` has a value
bounded below by a multiple of `h ^ d`. -/
private theorem exists_nodes {p : Polynomial ℝ} (hp : p.Monic) {h : ℝ} (hh : 0 < h) :
    ∃ τ : ℕ → ℝ, ∀ i : ℕ, τ i ∈ Icc (2 * i * h) ((2 * i + 1) * h) ∧
      (h / (2 * (p.natDegree + 1))) ^ p.natDegree ≤ |p.eval (τ i)| := by
  have pos : (0 : ℝ) < p.natDegree + 1 := by positivity
  have point (i : ℕ) : ∃ t ∈ Icc (2 * i * h) ((2 * i + 1) * h),
      (h / (2 * (p.natDegree + 1))) ^ p.natDegree ≤ |p.eval t| := by
    obtain ⟨k, hk, large⟩ := exists_large_eval hp (2 * i * h) (div_pos hh pos)
    have hk' : (k : ℝ) ≤ p.natDegree := by exact_mod_cast hk
    have step : k * (h / (p.natDegree + 1)) ≤ h := by
      rw [mul_div_assoc', div_le_iff₀ pos]
      nlinarith
    refine ⟨2 * i * h + k * (h / (p.natDegree + 1)), ⟨?_, ?_⟩, ?_⟩
    · have : 0 ≤ k * (h / (p.natDegree + 1)) := by positivity
      linarith
    · linarith
    · rwa [div_div, mul_comm _ (2 : ℝ)] at large
  choose τ mem large using point
  exact ⟨τ, fun i ↦ ⟨mem i, large i⟩⟩

/-- A smooth function on `[0, 1]` is approximated by a polynomial of degree at most `N`, with an
error controlled by its derivative of order `N + 1`. -/
private theorem exists_taylor {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {N : ℕ} {K : ℝ}
    (bound : ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv (N + 1) a t| ≤ K) :
    ∃ T : Polynomial ℝ, T.degree < (N + 1 : ℕ) ∧ T.eval 0 = a 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |a t - T.eval t| ≤ K * t ^ (N + 1) := by
  let coeff (k : ℕ) : ℝ := (k.factorial : ℝ)⁻¹ * iteratedDerivWithin k a (Icc 0 1) 0
  have value (t : ℝ) : (∑ k : Fin (N + 1), Polynomial.C (coeff k) * Polynomial.X ^ (k : ℕ)).eval t =
      taylorWithinEval a N (Icc 0 1) 0 t := by
    rw [taylor_within_apply, Polynomial.eval_finsetSum, ← Fin.sum_univ_eq_sum_range
      fun k ↦ ((k.factorial : ℝ)⁻¹ * (t - 0) ^ k) • iteratedDerivWithin k a (Icc 0 1) 0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      coeff, sub_zero, smul_eq_mul]
    ring
  refine ⟨_, Polynomial.degree_sum_fin_lt fun k : Fin (N + 1) ↦ coeff k, ?_, fun t ht ↦ ?_⟩
  · rw [value, taylorWithinEval_self]
  · have smooth : ContDiff ℝ (N + 1) a := ha.of_le (by exact_mod_cast le_top)
    have nonneg : 0 ≤ K := (abs_nonneg _).trans (bound 0 ⟨le_rfl, zero_le_one⟩)
    have error := taylor_mean_remainder_bound smooth.contDiffOn ht fun s hs ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (by exact_mod_cast smooth.contDiffAt) hs]
      exact bound s hs
    rw [value, ← Real.norm_eq_abs]
    refine error.trans ?_
    rw [sub_zero]
    have pos : 0 ≤ K * t ^ (N + 1) := mul_nonneg nonneg (pow_nonneg ht.1 _)
    exact div_le_self pos (by exact_mod_cast N.factorial_pos)

/-- A smooth function whose product with a monic polynomial is bounded by `B` on `[0, ρ]` is small
at `0`, up to an error controlled by its derivative of order `N + 1`. -/
private theorem abs_zero_le {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {p : Polynomial ℝ} (hp : p.Monic)
    {N : ℕ} {K B ρ : ℝ} (bound : ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv (N + 1) a t| ≤ K)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (small : ∀ t ∈ Icc (0 : ℝ) ρ, |p.eval t * a t| ≤ B) :
    |a 0| ≤ (N + 1) * (2 * N + 2) ^ N *
      ((2 * (2 * N + 2) * (p.natDegree + 1)) ^ p.natDegree * B * (ρ ^ p.natDegree)⁻¹ +
        K * ρ ^ (N + 1)) := by
  obtain ⟨T, deg, zero, error⟩ := exists_taylor ha bound
  have length : 0 < ρ / (2 * N + 2) := by positivity
  obtain ⟨τ, hτ⟩ := exists_nodes hp length
  rw [← zero]
  refine abs_eval_zero_le deg length (fun i _ ↦ (hτ i).1) fun i hi ↦ ?_
  obtain ⟨mem, large⟩ := hτ i
  have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi
  have low : 0 ≤ τ i := le_trans (by positivity) mem.1
  have high : τ i ≤ ρ := by
    refine mem.2.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have nonneg : 0 ≤ K := (abs_nonneg _).trans (bound 0 ⟨le_rfl, zero_le_one⟩)
  have first : |a (τ i)| ≤
      (2 * (2 * N + 2) * (p.natDegree + 1)) ^ p.natDegree * B * (ρ ^ p.natDegree)⁻¹ := by
    have prod := small (τ i) ⟨low, high⟩
    have split : ρ / (2 * N + 2) / (2 * (p.natDegree + 1)) =
        ρ / (2 * (2 * N + 2) * (p.natDegree + 1)) := by
      rw [div_div]
      congr 1
      ring
    rw [abs_mul] at prod
    rw [split, div_pow] at large
    have le := (mul_le_mul_of_nonneg_right large (abs_nonneg (a (τ i)))).trans prod
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at le
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  have second : |a (τ i) - T.eval (τ i)| ≤ K * ρ ^ (N + 1) :=
    (error (τ i) ⟨low, high.trans hρ'⟩).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ low high _) nonneg)
  calc |T.eval (τ i)| = |a (τ i) - (a (τ i) - T.eval (τ i))| := by rw [sub_sub_cancel]
    _ ≤ |a (τ i)| + |a (τ i) - T.eval (τ i)| := abs_sub _ _
    _ ≤ _ := add_le_add first second

/-- If `y ≤ C * (q * ρ ^ (-d) + ρ ^ (N + 1))` for all `ρ ∈ (0, 1]` and `N` is large, then `y` is at
most a multiple of `q ^ (1 - δ)`. -/
private theorem le_mul_rpow {d N : ℕ} {y q C K δ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ < 1) (hN : (d + 1) / δ ≤ N) (le : y ≤ K)
    (h : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → y ≤ C * (q * (ρ ^ d)⁻¹ + ρ ^ (N + 1))) :
    y ≤ (2 * C + K) * q ^ (1 - δ) := by
  rcases hq.eq_or_lt with rfl | pos
  · rw [Real.zero_rpow (by linarith), mul_zero]
    have lim : Tendsto (fun ρ : ℝ ↦ C * ρ ^ (N + 1)) (𝓝[>] 0) (𝓝 0) := by
      have cont : Continuous fun ρ : ℝ ↦ C * ρ ^ (N + 1) := by fun_prop
      simpa using (cont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto lim ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ρ hρ
    simpa using h ρ hρ.1 hρ.2
  have power : 0 ≤ q ^ (1 - δ) := Real.rpow_nonneg hq _
  rcases le_total q 1 with small | large
  · have d1 : (0 : ℝ) < d + 1 := by positivity
    have ε : 0 < δ / (d + 1) := div_pos hδ d1
    have key := h (q ^ (δ / (d + 1))) (Real.rpow_pos_of_pos pos _)
      (Real.rpow_le_one hq small ε.le)
    have first : q * ((q ^ (δ / (d + 1))) ^ d)⁻¹ ≤ q ^ (1 - δ) := by
      have le : δ / (d + 1) * d ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ d1]
        nlinarith
      calc q * ((q ^ (δ / (d + 1))) ^ d)⁻¹ = q ^ (1 + -(δ / (d + 1) * d)) := by
            rw [← Real.rpow_mul_natCast hq, ← Real.rpow_neg hq, Real.rpow_add pos, Real.rpow_one]
        _ ≤ q ^ (1 - δ) := Real.rpow_le_rpow_of_exponent_ge pos small (by linarith)
    have second : (q ^ (δ / (d + 1))) ^ (N + 1) ≤ q ^ (1 - δ) := by
      rw [← Real.rpow_mul_natCast hq]
      refine Real.rpow_le_rpow_of_exponent_ge pos small ?_
      rw [div_le_iff₀ hδ] at hN
      have le : 1 ≤ δ / (d + 1) * (N + 1 : ℕ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ d1]
        push_cast
        nlinarith
      linarith
    nlinarith
  · have one : 1 ≤ q ^ (1 - δ) := Real.one_le_rpow large (by linarith)
    nlinarith

/-- Dividing `|y * y| ^ (1 - ε / 2)` by `|y * y|` gives `|y| ^ (-ε)`, here for
`ε = 1 / (2 * (e + 1))`. -/
private theorem rpow_div_mul_self {y : ℝ} (hy : y ≠ 0) (e : ℕ) :
    |y * y| ^ (1 - 1 / (4 * (e + 1)) : ℝ) / |y * y| = |y| ^ (-(1 / (2 * (e + 1))) : ℝ) := by
  have pos : 0 < |y| := abs_pos.mpr hy
  have sq : |y * y| = |y| ^ (2 : ℝ) := by
    rw [abs_mul, Real.rpow_two, sq]
  rw [sq, ← Real.rpow_mul pos.le, ← Real.rpow_sub pos]
  congr 1
  field_simp
  ring

section Line

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The directional derivative of a smooth function is smooth. -/
private theorem contDiff_fderiv_apply {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (v : X) :
    ContDiff ℝ ∞ fun x ↦ fderiv ℝ f x v :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- The derivative of a smooth function along a line is a directional derivative. -/
private theorem hasDerivAt_line {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (x v : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (fderiv ℝ f (x + t • v) v) t := by
  have line : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact (hf.differentiable (by simp) (x + t • v)).hasFDerivAt.comp_hasDerivAt t line

/-- Every derivative of a smooth function along the lines parallel to `u` is a smooth function. -/
private theorem exists_iteratedDeriv_line {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (u : X) (n : ℕ) :
    ∃ g : X → ℝ, ContDiff ℝ ∞ g ∧
      ∀ x t, iteratedDeriv n (fun s : ℝ ↦ f (x + s • u)) t = g (x + t • u) := by
  induction n with
  | zero => exact ⟨f, hf, fun x t ↦ by simp⟩
  | succ n ih =>
    obtain ⟨g, hg, eq⟩ := ih
    refine ⟨_, contDiff_fderiv_apply hg u, fun x t ↦ ?_⟩
    rw [iteratedDeriv_succ, funext (eq x)]
    exact (hasDerivAt_line hg x u t).deriv

/-- The point `x + t • u` with `t ∈ [0, 1]` has norm at most `r + ‖u‖` if `x` has norm at most
`r`. -/
private theorem norm_add_smul_le {x u : X} {r t : ℝ} (hx : ‖x‖ ≤ r) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖x + t • u‖ ≤ r + ‖u‖ := by
  refine (norm_add_le _ _).trans (add_le_add hx ?_)
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

/-- A continuous function on a finite-dimensional space is bounded on every ball. -/
private theorem exists_abs_le_of_norm_le [FiniteDimensional ℝ X] {f : X → ℝ} (hf : Continuous f)
    (r : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖x‖ ≤ r → |f x| ≤ K := by
  have : ProperSpace X := FiniteDimensional.proper ℝ X
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : X) r).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max K 0, le_max_right _ _, fun x hx ↦
    (hK x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _)⟩

variable {u v : X} {P Q α β : X → ℝ}

/-- If `P α + Q β = 0` and `P` is constant along `v`, then `P (Q ∂α - α ∂Q) + Q² ∂β = 0` for the
derivatives `∂` along `v`. -/
private theorem derived_relation (hP : ConstantAlong v P) (hQ : ContDiff ℝ ∞ Q)
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) (rel : ∀ x, P x * α x + Q x * β x = 0) (x : X) :
    P x * (Q x * fderiv ℝ α x v - α x * fderiv ℝ Q x v) + Q x * Q x * fderiv ℝ β x v = 0 := by
  have sum : HasDerivAt (fun t : ℝ ↦ P x * α (x + t • v) + Q (x + t • v) * β (x + t • v)) _ 0 :=
    ((hasDerivAt_line hα x v 0).const_mul (P x)).add
      ((hasDerivAt_line hQ x v 0).mul (hasDerivAt_line hβ x v 0))
  have zero : (fun t : ℝ ↦ P x * α (x + t • v) + Q (x + t • v) * β (x + t • v)) = fun _ ↦ 0 := by
    funext t
    rw [← hP x t]
    exact rel _
  rw [zero] at sum
  have key := sum.unique (hasDerivAt_const 0 0)
  simp only [zero_smul, add_zero] at key
  linear_combination Q x * key - fderiv ℝ Q x v * rel x

/-- At a point `x` with `P x ≠ 0` the quotient `β / P` is bounded, uniformly in `x`, if on the
segment from `x` to `x + v` the function `α` is bounded and the numerator of the derivative of
`α / Q` along `v` satisfies a weak bound. -/
private theorem abs_div_le (hP : ConstantAlong v P) (hQ : ContDiff ℝ ∞ Q) (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) (rel : ∀ x, P x * α x + Q x * β x = 0) {e : ℕ} (he : MonicAlong v e Q)
    {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) {x : X} (hx : P x ≠ 0)
    (weak : ∀ t ∈ Icc (0 : ℝ) 1, |Q (x + t • v) * fderiv ℝ α (x + t • v) v -
      α (x + t • v) * fderiv ℝ Q (x + t • v) v| ≤
        C * |Q (x + t • v) * Q (x + t • v)| ^ (1 - 1 / (4 * (e + 1)) : ℝ))
    (bound : ∀ t ∈ Icc (0 : ℝ) 1, |α (x + t • v)| ≤ K) :
    |β x / P x| ≤ K / (1 / (e + 1) / 2) ^ e + 10 * C := by
  obtain ⟨q, mq, dq, eq⟩ := he x
  have cont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ β (x + t • v) v / P x) (Icc 0 1) :=
    (((contDiff_fderiv_apply hβ v).continuous.comp (by fun_prop)).div_const _).continuousOn
  have slope : ∀ t ∈ Icc (0 : ℝ) 1, q.eval t ≠ 0 → |fderiv ℝ β (x + t • v) v / P x| ≤
      C * (1 + |q.eval t| ^ (-(1 / (2 * (q.natDegree + 1))) : ℝ)) := by
    intro t ht ne
    have rel' := derived_relation hP hQ hα hβ rel (x + t • v)
    rw [hP x t] at rel'
    have weak' := weak t ht
    rw [← eq t] at ne ⊢
    rw [dq, ← rpow_div_mul_self ne e]
    have quotient : fderiv ℝ β (x + t • v) v / P x =
        -((Q (x + t • v) * fderiv ℝ α (x + t • v) v - α (x + t • v) * fderiv ℝ Q (x + t • v) v) /
          (Q (x + t • v) * Q (x + t • v))) := by
      field_simp
      linear_combination rel'
    rw [quotient, abs_neg, abs_div]
    calc _ ≤ C * |Q (x + t • v) * Q (x + t • v)| ^ (1 - 1 / (4 * (e + 1)) : ℝ) /
          |Q (x + t • v) * Q (x + t • v)| := by gcongr
      _ = C * (|Q (x + t • v) * Q (x + t • v)| ^ (1 - 1 / (4 * (e + 1)) : ℝ) /
          |Q (x + t • v) * Q (x + t • v)|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC
  -- a point of the segment at which the denominator is not small
  obtain ⟨i, hi, large⟩ := exists_large_eval mq 0 (h := 1 / (e + 1)) (by positivity)
  rw [dq] at hi large
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 0 + i * (1 / (e + 1)) := ⟨_, rfl⟩
  have mem : t ∈ Icc (0 : ℝ) 1 := by
    have hi' : (i : ℝ) ≤ e := by exact_mod_cast hi
    rw [ht, zero_add, mul_one_div]
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  rw [← ht, ← eq t] at large
  have pos : (0 : ℝ) < (1 / (e + 1) / 2) ^ e := by positivity
  have ne : Q (x + t • v) ≠ 0 := abs_pos.mp (pos.trans_le large)
  have value : |β (x + t • v) / P x| ≤ K / (1 / (e + 1) / 2) ^ e := by
    have rel' := rel (x + t • v)
    rw [hP x t] at rel'
    have quotient : β (x + t • v) / P x = -(α (x + t • v) / Q (x + t • v)) := by
      field_simp
      linear_combination rel'
    rw [quotient, abs_neg, abs_div]
    exact div_le_div₀ hK (bound t mem) pos large
  have near := abs_sub_le_of_monic mq (f := fun s : ℝ ↦ β (x + s • v) / P x)
    (fun s _ ↦ (hasDerivAt_line hβ x v s).div_const (P x)) cont slope mem
  simp only [zero_smul, add_zero] at near
  calc |β x / P x| = |β (x + t • v) / P x - (β (x + t • v) / P x - β x / P x)| := by
        rw [sub_sub_cancel]
    _ ≤ |β (x + t • v) / P x| + |β (x + t • v) / P x - β x / P x| := abs_sub _ _
    _ ≤ _ := add_le_add value near

end Line

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {u v : X}
  {P Q α β : X → ℝ}

/-- The numerator is bounded by almost the first power of the denominator. -/
theorem exists_weak_bound (h : SeparatedMonics u v P Q) (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) (rel : ∀ x, P x * α x + Q x * β x = 0) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖x‖ ≤ r → |α x| ≤ C * |Q x| ^ (1 - δ) := by
  obtain ⟨d, hd⟩ := h.monic_left
  obtain ⟨N, hN⟩ := exists_nat_ge ((d + 1) / δ)
  obtain ⟨g, hg, deriv⟩ := exists_iteratedDeriv_line hα u (N + 1)
  obtain ⟨Kα, hKα, leα⟩ := exists_abs_le_of_norm_le hα.continuous r
  obtain ⟨Kβ, hKβ, leβ⟩ := exists_abs_le_of_norm_le hβ.continuous (r + ‖u‖)
  obtain ⟨Kg, hKg, leg⟩ := exists_abs_le_of_norm_le hg.continuous (r + ‖u‖)
  -- the constant of the one-variable estimate
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (N + 1) * (2 * N + 2) ^ N := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (2 * (2 * N + 2) * (d + 1)) ^ d := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have C0 : 0 ≤ A * (B * Kβ + Kg) := by positivity
  refine ⟨2 * (A * (B * Kβ + Kg)) + Kα, by positivity, fun x hx ↦ ?_⟩
  obtain ⟨p, mp, dp, ep⟩ := hd x
  refine le_mul_rpow C0 hKα (abs_nonneg _) hδ hδ' hN (leα x hx) fun ρ hρ hρ' ↦ ?_
  have line : ContDiff ℝ ∞ fun s : ℝ ↦ α (x + s • u) := by fun_prop
  have key := abs_zero_le (N := N) (K := Kg) (B := |Q x| * Kβ) line mp
    (fun t ht ↦ by
      rw [deriv]
      exact leg _ (norm_add_smul_le hx ht)) hρ hρ' fun t ht ↦ by
      have eq : p.eval t * α (x + t • u) = -(Q x * β (x + t • u)) := by
        rw [← ep, ← h.constant_right x t]
        linarith [rel (x + t • u)]
      rw [eq, abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (leβ _ (norm_add_smul_le hx ⟨ht.1, ht.2.trans hρ'⟩)) (abs_nonneg _)
  rw [zero_smul, add_zero, dp, ← hA, ← hB] at key
  have power : 0 ≤ (ρ ^ d)⁻¹ := by positivity
  have power' : 0 ≤ ρ ^ (N + 1) := by positivity
  calc |α x| ≤ A * (B * (|Q x| * Kβ) * (ρ ^ d)⁻¹ + Kg * ρ ^ (N + 1)) := key
    _ = A * (B * Kβ * (|Q x| * (ρ ^ d)⁻¹) + Kg * ρ ^ (N + 1)) := by ring
    _ ≤ A * ((B * Kβ + Kg) * (|Q x| * (ρ ^ d)⁻¹) + (B * Kβ + Kg) * ρ ^ (N + 1)) := by
        gcongr
        · exact le_add_of_nonneg_right hKg
        · exact le_add_of_nonneg_left (mul_nonneg B0 hKβ)
    _ = A * (B * Kβ + Kg) * (|Q x| * (ρ ^ d)⁻¹ + ρ ^ (N + 1)) := by ring

/-- The numerator is locally bounded by the denominator. -/
theorem exists_bound (h : SeparatedMonics u v P Q) (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (rel : ∀ x, P x * α x + Q x * β x = 0) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖x‖ ≤ r → |α x| ≤ C * |Q x| := by
  obtain ⟨d, hd⟩ := h.monic_left
  obtain ⟨e, he⟩ := h.monic_right
  have e1 : (1 : ℝ) ≤ e + 1 := le_add_of_nonneg_left e.cast_nonneg
  -- the weak bound for the relation differentiated along `v`
  obtain ⟨C, hC, weak⟩ := exists_weak_bound h.sq_right
    ((h.smooth_right.mul (contDiff_fderiv_apply hα v)).sub
      (hα.mul (contDiff_fderiv_apply h.smooth_right v)))
    (contDiff_fderiv_apply hβ v)
    (derived_relation h.constant_left h.smooth_right hα hβ rel)
    (δ := 1 / (4 * (e + 1))) (by positivity)
    ((div_lt_one (by positivity)).mpr (by linarith)) (r + 1 + ‖v‖)
  obtain ⟨K, hK, bound⟩ := exists_abs_le_of_norm_le hα.continuous (r + 1 + ‖v‖)
  refine ⟨K / (1 / (e + 1) / 2) ^ e + 10 * C, by positivity, fun x hx ↦ ?_⟩
  -- the estimate is a closed condition, and it holds where `P` does not vanish
  have closed : IsClosed {y | |α y| ≤ (K / (1 / (e + 1) / 2) ^ e + 10 * C) * |Q y|} :=
    isClosed_le hα.continuous.abs (continuous_const.mul h.smooth_right.continuous.abs)
  refine closed.closure_subset (mem_closure_iff_frequently.mpr ?_)
  have near : ∀ᶠ y in 𝓝 x, ‖y‖ < r + 1 :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by linarith)
  refine ((hd.frequently x).and_eventually near).mono fun y ⟨ne, hy⟩ ↦ ?_
  have quotient := abs_div_le h.constant_left h.smooth_right hα hβ rel he hC hK ne
    (fun t ht ↦ weak _ (norm_add_smul_le hy.le ht)) fun t ht ↦
      bound _ (norm_add_smul_le hy.le ht)
  have eq : α y = -(β y / P y) * Q y := by
    field_simp
    linear_combination rel y
  change |α y| ≤ _
  rw [eq, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_right quotient (abs_nonneg _)

end Resolution
