module

public import Submersion.PowerIdeal.Membership
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hadamard division and its derivatives

Integrate the gradient along the segment from p to x. Every additional
derivative in x multiplies the integrand by one power of the segment
parameter. All coefficient functions are smooth on the whole space.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submersion.PowerIdeal

def basis (i : Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ i

def diff (i : Fin 3) (f : Space → ℝ) (x : Space) := fderiv ℝ f x (basis i)

def jet : List (Fin 3) → (Space → ℝ) → Space → ℝ
  | [], f => f
  | i :: w, f => jet w (diff i f)

variable {f : Space → ℝ}

theorem diff_smooth (s : ContDiff ℝ ∞ f) (i : Fin 3) : ContDiff ℝ ∞ (diff i f) :=
  (s.fderiv_right (by simp)).clm_apply contDiff_const

theorem jet_smooth (s : ContDiff ℝ ∞ f) (w : List (Fin 3)) : ContDiff ℝ ∞ (jet w f) := by
  induction w generalizing f with
  | nil => exact s
  | cons i w ih => exact ih (diff_smooth s i)

def along (p x : Space) (t : ℝ) := p + t • (x-p)

def average (p : Space) (j : ℕ) (f : Space → ℝ) (x : Space) :=
  ∫ t in Ioc (0:ℝ) 1, t^j * f (along p x t)

variable (p : Space)

private theorem integrand (s : ContDiff ℝ ∞ f) (j : ℕ) :
    ContDiff ℝ ∞ (fun q : Space × ℝ ↦ q.2^j * f (along p q.1 q.2)) :=
  (contDiff_snd.pow j).mul (s.comp (by unfold along; fun_prop))

theorem average_smooth (s : ContDiff ℝ ∞ f) (j : ℕ) : ContDiff ℝ ∞ (average p j f) :=
  ContDiff.parametric_integral (f := fun x t ↦ t^j * f (along p x t))
    isCompact_Icc Ioc_subset_Icc_self measure_Ioc_lt_top.ne (integrand p s j)

private theorem integrand_deriv (s : ContDiff ℝ ∞ f) (j : ℕ) (x : Space) (t : ℝ) :
    fderiv ℝ (fun y ↦ t^j * f (along p y t)) x =
      t^(j+1) • fderiv ℝ f (along p x t) := by
  have a : HasFDerivAt (fun y ↦ along p y t) (t • ContinuousLinearMap.id ℝ Space) x :=
    (((hasFDerivAt_id x).sub_const p).const_smul t).const_add p
  have e := (((s.differentiable (by simp) _).hasFDerivAt.comp x a).const_smul (t^j)).fderiv
  refine e.trans ?_
  apply ContinuousLinearMap.ext
  intro v
  change t^j * fderiv ℝ f (along p x t) (t • v) = t^(j+1) * fderiv ℝ f (along p x t) v
  rw [map_smul, smul_eq_mul, pow_succ, mul_assoc]

theorem diff_average (s : ContDiff ℝ ∞ f) (i : Fin 3) (j : ℕ) :
    diff i (average p j f) = average p (j+1) (diff i f) := by
  funext x
  have h := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (s := Ioc (0:ℝ) 1)
    (μ := volume) (f := fun y t ↦ t^j * f (along p y t)) (x₀ := x)
    univ_mem isCompact_Icc measure_Ioc_lt_top.ne Ioc_subset_Icc_self
    (((integrand p s j).of_le (by simp)).contDiffOn)
  have c : Continuous (fun t : ℝ ↦ t^(j+1) • fderiv ℝ f (along p x t)) :=
    (continuous_id.pow _).smul ((s.continuous_fderiv (by simp)).comp (by unfold along; fun_prop))
  unfold diff average
  rw [h.fderiv]
  simp_rw [integrand_deriv p s j x]
  exact ContinuousLinearMap.integral_apply (c.integrableOn_Icc.mono_set Ioc_subset_Icc_self) _

theorem jet_average (s : ContDiff ℝ ∞ f) (w : List (Fin 3)) (j : ℕ) :
    jet w (average p j f) = average p (j+w.length) (jet w f) := by
  induction w generalizing f j with
  | nil => rfl
  | cons i w ih =>
    rw [jet, diff_average p s, ih (diff_smooth s i), jet, List.length_cons,
      show j + 1 + w.length = j + (w.length + 1) by omega]

theorem drop_jet (s : ContDiff ℝ ∞ f) (i : Fin 3) (w : List (Fin 3))
    (z : jet (i :: w) f p = 0) : jet w (average p 0 (diff i f)) p = 0 := by
  change jet w (diff i f) p = 0 at z
  rw [jet_average p (diff_smooth s i)]
  simp [average, along, z]

theorem hadamard (s : ContDiff ℝ ∞ f) (x : Space) :
    f x - f p = ∑ i, coord p i x * average p 0 (diff i f) x := by
  let H (t) := fderiv ℝ f (along p x t)
  have c : Continuous H := (s.continuous_fderiv (by simp)).comp (by unfold along; fun_prop)
  have d (t : ℝ) : HasDerivAt (fun r ↦ f (along p x r)) (H t (x-p)) t := by
    have a : HasDerivAt (along p x) (x-p) t := by
      simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (x-p)).const_add p
    exact (s.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t a
  let L := ∫ t in Ioc (0:ℝ) 1, H t
  have eval (v) : L v = ∫ t in Ioc (0:ℝ) 1, H t v :=
    ContinuousLinearMap.integral_apply (c.integrableOn_Icc.mono_set Ioc_subset_Icc_self) _
  have eq : f x - f p = L (x-p) := by
    rw [eval, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ d t)
        ((c.clm_apply continuous_const).intervalIntegrable _ _)]
    simp [along, add_sub_cancel]
  have span : ∑ i, coord p i x • basis i = x-p :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (x-p)
  rw [eq, ← span, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, eval]
  simp [H, average, diff]

end Submersion.PowerIdeal
