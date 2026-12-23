import Hopf.LatitudePull
import Hopf.NormalCoordinate

/-!
# The actual quadratic family in longitude and latitude coordinates
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface

open Normal (Space hor ver)

def metric (t r : ℝ) : Normal.Tensor := pull (gForm t r)

def M (t : ℝ) : Normal.Tensor := pull (baseForm t)

def P (t : ℝ) : Normal.Tensor := pull (perturb t)

def secondForm (t : ℝ) (p : E) : Form :=
  (2 : ℝ)⁻¹ • (gForm t 1 p + gForm t (-1) p) - baseForm t p

def Q (t : ℝ) : Normal.Tensor := pull (secondForm t)

attribute [local irreducible] gForm baseForm perturb

theorem second_apply (t : ℝ) (p u v : E) : secondForm t p u v = qTerm t p u v := by
  simp only [secondForm, sub_apply, smul_apply, add_apply, smul_eq_mul, base_apply,
    gForm_apply, g, deformed]
  ring

theorem varied_eq (t r : ℝ) : Normal.varied (M t) (P t) (Q t) r = metric t r := by
  funext y
  apply ContinuousLinearMap.ext
  intro i
  apply ContinuousLinearMap.ext
  intro j
  simp only [Normal.varied, M, P, Q, metric, add_apply, smul_apply, smul_eq_mul,
    pull_apply, base_apply, perturb_apply, second_apply, gForm_apply]
  rfl

theorem smooth_metric (t r : ℝ) (y : Space) : ContDiffAt ℝ ∞ (metric t r) y :=
  smooth_pull (smooth_gForm contDiffAt_const contDiffAt_const contDiffAt_id (unit y))

theorem symmetric_metric (t r : ℝ) (y : Space) : Normal.sym (metric t r y) :=
  pull_sym (fun u v ↦ by rw [gForm_apply, gForm_apply, g_symm])

theorem regular_M (t : ℝ) (x : Param) : Normal.Regular (M t) x := by
  unfold M
  rw [baseForm]
  exact ⟨Eventually.of_forall (smooth_metric _ _), Eventually.of_forall (symmetric_metric _ _)⟩

theorem vanish (t : ℝ) (x : Param) : P t (hor x) = 0 := by
  apply ContinuousLinearMap.ext
  intro i
  apply ContinuousLinearMap.ext
  intro j
  rw [P, pull_apply, chart_hor, perturb_zero t (zs_belt x) (zt_belt x)]
  rfl

theorem tangentZero (t : ℝ) (x : Param) : Normal.TangentZero (P t) x := by
  refine ⟨⟨Eventually.of_forall fun y ↦ ?_, Eventually.of_forall fun y ↦ ?_⟩,
    Eventually.of_forall fun y i j ↦ ?_⟩
  · exact smooth_pull (smooth_perturb contDiffAt_const contDiffAt_id (unit y))
  · apply pull_sym
    intro u v
    simp only [perturb, smul_apply, sub_apply, smul_eq_mul, gForm_apply, g_symm _ _ _ u v]
  · rw [Normal.restriction, vanish]
    rfl

theorem regular_Q (t : ℝ) (x : Param) : Normal.Regular (Q t) x := by
  refine ⟨Eventually.of_forall fun y ↦ ?_, Eventually.of_forall fun y ↦ ?_⟩
  · apply smooth_pull
    have sm (r : ℝ) : ContDiffAt ℝ ∞ (gForm t r) (chart y) :=
      smooth_gForm contDiffAt_const contDiffAt_const contDiffAt_id (unit y)
    unfold secondForm baseForm
    exact (((sm 1).add (sm (-1))).const_smul (2 : ℝ)⁻¹).sub (sm 0)
  · apply pull_sym
    intro u v
    simp only [secondForm, sub_apply, smul_apply, add_apply, smul_eq_mul, base_apply,
      gForm_apply, g_symm _ _ _ u v, initial_symm _ _ u v]

end Hopf.Ambient.Latitude
