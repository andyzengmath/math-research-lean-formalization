module

public import Submersion.Interval.Local.Scale
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Real monic division in a Banach space

The integral quotient is smooth on the original interval and loses one
derivative in the finite-order estimate. Its j-th derivative at the root
is the next derivative of the dividend divided by j+1.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submersion.Interval.Local

open Factorization

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V}
  {a z B : ℝ} {n : ℕ}

def secant (z : ℝ) (f : ℝ → V) (j : ℕ) (x t : ℝ) :=
  t^j • iteratedDeriv (j+1) f ((x-z)*t+z)

def divided (z : ℝ) (f : ℝ → V) (x : ℝ) := ∫ t in Ioc (0:ℝ) 1, secant z f 0 x t

private theorem inside {x t : ℝ} (hz : z ∈ box a) (hx : x ∈ box a) (ht : t ∈ Icc 0 1) :
    (x-z)*t+z ∈ box a := by
  rw [add_comm, mul_comm]
  exact (convex_Ioo (-a) a).add_smul_sub_mem hz hx ht

theorem divided_smooth (s : ContDiffOn ℝ ∞ f (box a)) (hz : z ∈ box a) :
    ContDiffOn ℝ ∞ (divided z f) (box a) := by
  refine ContDiffOn.parametric_integral (f := secant z f 0)
    isOpen_Ioo isCompact_Icc Ioc_subset_Icc_self ?_ measure_Ioc_lt_top.ne
  change ContDiffOn ℝ ∞ (fun y : ℝ × ℝ ↦ secant z f 0 y.1 y.2) _
  simp only [secant, pow_zero, one_smul, zero_add]
  exact (smooth_jet isOpen_Ioo s 1).comp (f := fun y : ℝ × ℝ ↦ (y.1-z)*y.2+z)
    (by fun_prop) (fun _ h ↦ inside hz h.1 h.2)

theorem sub_eq_smul [CompleteSpace V] (s : ContDiffOn ℝ ∞ f (box a))
    (hz : z ∈ box a) {x : ℝ} (hx : x ∈ box a) :
    f x - f z = (x-z) • divided z f x := by
  by_cases h : x = z
  · simp [h]
  have ne := sub_ne_zero.mpr h
  have sub : uIcc z x ⊆ box a := ordConnected_Ioo.uIcc_subset hz hx
  have c : ContinuousOn (deriv f) (box a) :=
    (s.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)).continuousOn
  have e := intervalIntegral.integral_deriv_eq_sub (a := z) (b := x)
    (fun t ht ↦ (s.contDiffAt (isOpen_Ioo.mem_nhds (sub ht))).differentiableAt (by simp))
    (c.mono sub).intervalIntegrable
  simp only [divided, secant, pow_zero, one_smul, zero_add, iteratedDeriv_one]
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_add (deriv f) ne, mul_zero, zero_add,
    mul_one, sub_add_cancel, smul_inv_smul₀ ne, e]

private theorem secant_integrable (s : ContDiffOn ℝ ∞ f (box a)) (hz : z ∈ box a)
    (j : ℕ) {x : ℝ} (hx : x ∈ box a) :
    IntegrableOn (secant z f j x) (Ioc 0 1) := by
  have co : ContinuousOn (secant z f j x) (Icc 0 1) :=
    (continuousOn_id.pow j).smul ((smooth_jet isOpen_Ioo s (j+1)).continuousOn.comp
      (f := fun t ↦ (x-z)*t+z) (by fun_prop) (fun _ ht ↦ inside hz hx ht))
  exact co.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private theorem secant_bound (b : Bound (box a) n f B) (hz : z ∈ box a)
    {j : ℕ} (hj : j+1 ≤ n) {x t : ℝ} (hx : x ∈ box a) (ht : t ∈ Ioc 0 1) :
    ‖secant z f j x t‖ ≤ B := by
  rw [secant, norm_smul, norm_pow, Real.norm_of_nonneg ht.1.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans
    (b.jets.2 _ (inside hz hx (Ioc_subset_Icc_self ht)) _ hj)

private theorem secant_deriv (s : ContDiffOn ℝ ∞ f (box a))
    (hz : z ∈ box a) (j : ℕ) {x t : ℝ} (hx : x ∈ box a) (ht : t ∈ Ioc 0 1) :
    HasDerivAt (fun y ↦ secant z f j y t) (secant z f (j+1) x t) x := by
  have ds := ((smooth_jet isOpen_Ioo s (j+1)).contDiffAt (isOpen_Ioo.mem_nhds
    (inside hz hx (Ioc_subset_Icc_self ht)))).differentiableAt (by simp)
  have dh := (((hasDerivAt_id' x).sub_const z).mul_const t).add_const z
  simpa only [secant, Function.comp_def, Pi.smul_def, one_mul, smul_smul,
    ← pow_succ, ← iteratedDeriv_succ] using (ds.hasDerivAt.scomp x dh).const_smul (t^j)

theorem divided_jet (b : Bound (box a) n f B) (hz : z ∈ box a)
    (j : ℕ) (hj : j+1 ≤ n) {x : ℝ} (hx : x ∈ box a) :
    iteratedDeriv j (divided z f) x = ∫ t in Ioc (0:ℝ) 1, secant z f j x t := by
  induction j generalizing x with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ j ih =>
    have eq : iteratedDeriv j (divided z f) =ᶠ[𝓝 x]
        fun y ↦ ∫ t in Ioc (0:ℝ) 1, secant z f j y t :=
      (isOpen_Ioo.eventually_mem hx).mono fun _ h ↦ ih (by omega) h
    rw [iteratedDeriv_succ, eq.deriv_eq]
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ B)
      (F := secant z f j) (F' := secant z f (j+1)) (isOpen_Ioo.mem_nhds hx)
      ((isOpen_Ioo.eventually_mem hx).mono fun _ h ↦
        (secant_integrable b.on hz j h).aestronglyMeasurable)
      (secant_integrable b.on hz j hx)
      (secant_integrable b.on hz (j+1) hx).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun _ ht _ hy ↦
        secant_bound b hz hj hy ht))
      (integrableOn_const measure_Ioc_lt_top.ne)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht _ hy ↦
        secant_deriv b.on hz j hy ht)).2.deriv

theorem Bound.divided_bound (b : Bound (box a) (n+1) f B) (hz : z ∈ box a) :
    Bound (box a) n (divided z f) B := by
  refine ⟨fun _ h ↦ (divided_smooth b.on hz).contDiffAt (isOpen_Ioo.mem_nhds h), b.jets.1, ?_⟩
  intro x hx j hj
  rw [divided_jet b hz j (Nat.succ_le_succ hj) hx]
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
    (fun _ ht ↦ secant_bound b hz (Nat.succ_le_succ hj) hx ht)).trans_eq ?_
  rw [Real.volume_real_Ioc]
  norm_num

theorem divided_at [CompleteSpace V] (b : Bound (box a) n f B) (hz : z ∈ box a)
    (j : ℕ) (hj : j+1 ≤ n) :
    iteratedDeriv j (divided z f) z = (j+1 : ℝ)⁻¹ • iteratedDeriv (j+1) f z := by
  have pow : (∫ t in Ioc (0:ℝ) 1, t^j) = (j+1 : ℝ)⁻¹ := by
    have d (t : ℝ) : HasDerivAt (fun x : ℝ ↦ x^(j+1) / (j+1:ℝ)) (t^j) t := by
      simpa [mul_div_cancel_left₀, show (j+1:ℝ) ≠ 0 by positivity] using
        (hasDerivAt_pow (j+1) t).div_const (j+1:ℝ)
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ d t)
        ((continuous_id.pow j).intervalIntegrable _ _)]
    simp
  rw [divided_jet b hz j hj hz]
  simp only [secant, sub_self, zero_mul, zero_add, integral_smul_const, pow]

end Submersion.Interval.Local
