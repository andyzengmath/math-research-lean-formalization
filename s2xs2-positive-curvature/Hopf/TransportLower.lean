import Hopf.ChartShape
import Hopf.LiftMetric

/-!
# Recentering the first deformation tensor

The derivative of the chart pullback has a base-point term and two moving-vector terms.
The centered chart identifies the base-point term on tangent vectors. Symmetry of the
second derivative of the position map gives the correction to the lowered symbol.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Deformation
open Cheeger

attribute [local irreducible] timeBlock chartMetric gForm

private def firstForm (q : E) : Form :=
  (gForm 1 0 q - gForm 0 0 q) + (1/3 : ℝ) • (gForm (-1) 0 q - gForm 0 0 q) -
    (1/12 : ℝ) • (gForm 2 0 q - gForm 0 0 q)

private theorem firstForm_apply (q u v : E) : firstForm q u v = firstTensor q u v := by
  simp only [firstForm, add_apply, smul_apply, sub_apply, smul_eq_mul, gForm_apply,
    g_initial, initial, firstTensor]
  ring

private theorem firstForm_symm (q : E) : Symmetric (firstForm q) := by
  intro u v
  simp only [firstForm_apply, firstTensor, hLabel, symProd]
  ring

private theorem firstForm_smooth (q : E) : ContDiffAt ℝ ∞ firstForm q := by
  apply smooth_operator
  apply smooth_operator
  simp only [firstForm_apply, firstTensor]
  fun_prop

private theorem position_deriv (p z : E) : HasFDerivAt (position p) (velocity p z) z := by
  have hs : ContDiffAt ℝ ∞ (chart p) (proj p z) :=
    smooth_chart (p := fun _ ↦ p) contDiffAt_const (z := fun y ↦ y) contDiffAt_id
  exact (hs.differentiableAt (by simp)).hasFDerivAt.comp z (proj p).hasFDerivAt

private theorem diff_position (p : E) : fderiv ℝ (position p) = velocity p :=
  funext fun z ↦ (position_deriv p z).fderiv

/-- On tangent slots the derivative with fixed ambient inputs agrees with the centered chart. -/
private theorem centered_component {q a b c : E} (hq : unitSphereProduct q)
    (ha : tangentAt q a) (hb : tangentAt q b) (hc : tangentAt q c) :
    fderiv ℝ firstForm q a b c = fderiv ℝ (timeBlock 0 q) 0 a b c := by
  have line : HasDerivAt (fun s : ℝ ↦ q + s • a) a 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add q
  have rate (x : E) : radialRate (q + (0 : ℝ) • a) (fun _ ↦ x) := by
    refine ⟨0, 0, ?_⟩
    simp only [zero_smul]
    change HasDerivAt (fun _ : ℝ ↦ x) (0 : E) 0
    exact hasDerivAt_const _ _
  have f := (firstForm_smooth q).differentiableAt (by simp)
  have d := f.hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp)
  have eval := (d.clm_apply (hasDerivAt_const (0 : ℝ) b)).clm_apply (hasDerivAt_const (0 : ℝ) c)
  have label := firstTensor_deriv line (rate b) (rate c)
  simp only [Function.comp_def, firstForm_apply, map_zero, add_zero] at eval
  simp only [zero_smul, add_zero] at label
  rw [block_first hq, proj_eq ha, proj_eq hb, proj_eq hc]
  exact eval.unique label

private theorem recentered_component {p : E} (hp : unitSphereProduct p) (z u v w : E) :
    let q := position p z
    let V := velocity p z
    let H := fderiv ℝ (velocity p) z
    fderiv ℝ (timeBlock 0 p) z u v w =
      fderiv ℝ (timeBlock 0 q) 0 (V u) (V v) (V w) +
        firstForm q (H u v) (V w) + firstForm q (V v) (H u w) := by
  dsimp only
  have hq : unitSphereProduct (position p z) := chart_unit p _ hp (proj_tangent hp z)
  have hv := ((position_smooth p).fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  rw [diff_position] at hv
  have slot (x : E) := hv.hasFDerivAt.clm_apply (hasFDerivAt_const x z)
  have form := ((firstForm_smooth _).differentiableAt (by simp)).hasFDerivAt.comp z
    (position_deriv p z)
  have eval := (form.clm_apply (slot v)).clm_apply (slot w)
  simp only [Function.comp_apply] at eval
  have pull : (fun y ↦ timeBlock 0 p y v w) =
      fun y ↦ firstForm (position p y) (velocity p y v) (velocity p y w) := by
    funext y
    rw [firstForm_apply, timeBlock_zero]
    rfl
  rw [← form_derivative ((timeBlock_smooth 0 hp).differentiable (by simp) z), pull, eval.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add]
  rw [centered_component hq (velocity_tangent hp z u) (velocity_tangent hp z v)
    (velocity_tangent hp z w)]
  ring

/-- Recentering the lowered first deformation symbols at the actual chart position. -/
theorem transport_lower {p : E} (hp : unitSphereProduct p) (z u v w : E) :
    let q := position p z
    let V := velocity p z
    lower (fderiv ℝ (timeBlock 0 p) z) u v w =
      lower (fderiv ℝ (timeBlock 0 q) 0) (V u) (V v) (V w) +
        firstTensor q (fderiv ℝ (velocity p) z u v) (V w) := by
  dsimp only
  have symm := ((position_smooth p).contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
  change ∀ a b, fderiv ℝ (fderiv ℝ (position p)) z a b =
    fderiv ℝ (fderiv ℝ (position p)) z b a at symm
  rw [diff_position] at symm
  rw [lower_apply, lower_apply, recentered_component hp z u v w, recentered_component hp z v u w,
    recentered_component hp z w u v]
  rw [symm v u, symm w u, symm w v, firstForm_symm _ (velocity p z v), ← firstForm_apply]
  ring

end Hopf.Ambient.Deformation
