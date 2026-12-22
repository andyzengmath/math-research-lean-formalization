module

public import Submersion.Interval.Fractions.Quotients
public import Submersion.Interval.Local.LinearDivision

/-!
# Division at the endpoints

The smoothness order is fixed before enlarging the interval. Each finite
order can use its own neighborhood. The identity for the integral quotient
holds locally at both endpoints, as needed for regular fractions.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local

variable {a z x B : ℝ} {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : ℝ → V}

theorem widen (ha : 0 < a) {P : ℝ → Prop} (h : ∀ x ∈ window a, ∀ᶠ y in 𝓝 x, P y) :
    ∃ r > a, ∀ t ∈ box r, P t := by
  have l : -a ≤ a := by linarith
  obtain ⟨u, pu, hu⟩ := Metric.eventually_nhds_iff.mp (h _ (left_mem_Icc.mpr l))
  obtain ⟨v, pv, hv⟩ := Metric.eventually_nhds_iff.mp (h _ (right_mem_Icc.mpr l))
  refine ⟨a + min u v, by linarith [lt_min pu pv], ?_⟩
  rintro t ⟨l, r⟩
  by_cases h₁ : t < -a
  · apply hu
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left u v]
  by_cases h₂ : a < t
  · apply hv
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_right u v]
  exact (h t ⟨le_of_not_gt h₁, le_of_not_gt h₂⟩).self_of_nhds

theorem wide_mem {r : ℝ} (hr : a < r) (hx : x ∈ window a) : x ∈ box r :=
  ⟨(neg_lt_neg hr).trans_le hx.1, hx.2.trans_lt hr⟩

theorem closed_division_smooth (ha : 0 < a) (hz : z ∈ window a)
    (h : ∀ y ∈ window a, ContDiffAt ℝ ∞ f y) (hx : x ∈ window a) :
    ContDiffAt ℝ ∞ (divided z f) x := by
  apply contDiffAt_infty.mpr
  intro k
  obtain ⟨r, hr, p⟩ := widen ha (P := fun t ↦ ContDiffAt ℝ k (deriv f) t)
    fun t ht ↦ ((h t ht).derivWithin (m := k) (by simp)).eventually (by simp)
  have d : ContDiffOn ℝ k (divided z f) (box r) := by
    refine ContDiffOn.parametric_integral (n := k) (f := secant z f 0)
      isOpen_Ioo isCompact_Icc Ioc_subset_Icc_self ?_ measure_Ioc_lt_top.ne
    change ContDiffOn ℝ k (fun y : ℝ × ℝ ↦ secant z f 0 y.1 y.2) _
    simp only [secant, pow_zero, one_smul, zero_add, iteratedDeriv_one]
    have sm : ContDiffOn ℝ k (deriv f) (box r) := fun t ht ↦ (p t ht).contDiffWithinAt
    refine sm.comp (f := fun y : ℝ × ℝ ↦ (y.1-z)*y.2+z) (by fun_prop) ?_
    intro y hy
    dsimp
    rw [add_comm, mul_comm]
    exact (convex_Ioo (-r) r).add_smul_sub_mem (wide_mem hr hz) hy.1 hy.2
  exact d.contDiffAt (isOpen_Ioo.mem_nhds (wide_mem hr hx))

variable [CompleteSpace V]

theorem closed_identity (ha : 0 < a) (hz : z ∈ window a)
    (h : ∀ y ∈ window a, ContDiffAt ℝ ∞ f y) (hx : x ∈ window a) :
    ∀ᶠ t in 𝓝 x, f t - f z = (t-z) • divided z f t := by
  obtain ⟨r, hr, p⟩ := widen ha (P := fun t ↦ ContDiffAt ℝ 1 f t)
    fun t ht ↦ ((h t ht).of_le (m := 1) (by simp)).eventually (by simp)
  filter_upwards [isOpen_Ioo.eventually_mem (wide_mem hr hx)] with y hy
  by_cases e : y = z
  · simp [e]
  have ne := sub_ne_zero.mpr e
  have sub : uIcc z y ⊆ box r := ordConnected_Ioo.uIcc_subset (wide_mem hr hz) hy
  have c : ContinuousOn (deriv f) (uIcc z y) := fun t ht ↦
    ((p t (sub ht)).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have eq := intervalIntegral.integral_deriv_eq_sub (a := z) (b := y)
    (fun t ht ↦ (p t (sub ht)).differentiableAt one_ne_zero) c.intervalIntegrable
  simp only [divided, secant, pow_zero, one_smul, zero_add, iteratedDeriv_one]
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_add (deriv f) ne, mul_zero, zero_add,
    mul_one, sub_add_cancel, smul_inv_smul₀ ne, eq]

end Submersion.Interval.Fractions
