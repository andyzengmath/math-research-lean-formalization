import Hopf.SurfaceChart
import Hopf.Tangent

/-!
# Lowering surface acceleration in the ambient metric

Differentiating the chart pullback produces one acceleration term for each vector slot.
In the lowered connection, only the acceleration of the two input vectors remains.
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient.Surface

/-- Joint smoothness of the ambient bilinear form at a unit sphere pair. -/
@[fun_prop]
theorem smooth_gForm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : X → E} {t r : X → ℝ} {x : X}
    (ht : ContDiffAt ℝ ∞ t x) (hr : ContDiffAt ℝ ∞ r x)
    (hp : ContDiffAt ℝ ∞ p x) (hx : unitSphereProduct (p x)) :
    ContDiffAt ℝ ∞ (fun y ↦ gForm (t y) (r y) (p y)) x := by
  apply smooth_operator
  apply smooth_operator
  exact smooth_g ht.fst'.fst' hr.fst'.fst' hp.fst'.fst' contDiffAt_snd.fst' contDiffAt_snd
    (denominator_pos _ hx).ne'

private theorem velocity_center {p u : E} (hu : tangentAt p u) : velocity p 0 u = u := by
  simp only [velocity, map_zero, chart_fderiv_zero, ContinuousLinearMap.comp_apply, proj_eq hu]

attribute [local irreducible] g gForm chartMetric

private theorem metric_derivative (t r : ℝ) {p w u v : E} (hp : unitSphereProduct p)
    (hw : tangentAt p w) (hu : tangentAt p u) (hv : tangentAt p v) :
    fderiv ℝ (chartMetric t r p) 0 w u v =
      fderiv ℝ (gForm t r) p w u v + gForm t r p (Deformation.acceleration p w u) v +
        gForm t r p u (Deformation.acceleration p w v) := by
  have hg : ContDiffAt ℝ ∞ (gForm t r) p :=
    smooth_gForm contDiffAt_const contDiffAt_const contDiffAt_id hp
  have hc := (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (Deformation.chart_center p w) (by simp [chart_zero])
  have hR := ((hc.clm_apply (Deformation.velocity_derivative p w u)).clm_apply
    (Deformation.velocity_derivative p w v)).add_const (dot6 (radial p u) (radial p v))
  have hl : HasDerivAt (fun s : ℝ ↦ s • w) w 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const w
  have hs := (chartMetric_smooth t r hp).differentiable (by simp) 0
  have hL := ((hs.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).clm_apply
    (hasDerivAt_const (0 : ℝ) u)).clm_apply (hasDerivAt_const (0 : ℝ) v)
  simp only [Function.comp_def, map_zero, add_zero, chartMetric_apply, chartPair,
    ← gForm_apply] at hL
  simp only [Function.comp_def, zero_smul, map_zero, chart_zero, velocity_center hu,
    velocity_center hv, add_apply, proj_eq hw, proj_eq hu, proj_eq hv] at hR
  exact hL.unique hR

private theorem acceleration_comm (p u v : E) :
    Deformation.acceleration p u v = Deformation.acceleration p v u := by
  simp only [Deformation.acceleration, dot_comm u.1 v.1, dot_comm u.2 v.2]

/-- The chart Christoffel symbol paired with any tangent vector in the ambient metric. -/
theorem gamma_lower {t r : ℝ} (ha : Admissible t r) {p u v n : E} (hp : unitSphereProduct p)
    (hu : tangentAt p u) (hv : tangentAt p v) (hn : tangentAt p n) :
    gForm t r p (gamma (chartMetric t r p) 0 u v) n =
      gForm t r p (Deformation.acceleration p u v) n + lower (fderiv ℝ (gForm t r) p) u v n := by
  have hi := (chartMetric_positive ha hp).invertible
  have ht := chart_christoffel_tangent t r hp 0 u v hi
  change gForm t r p (christoffel _ _ u v) n = _
  rw [gForm_apply, ← chartMetric_at_center t r ht hn, christoffel_lower hi,
    lower_apply, lower_apply, metric_derivative t r hp hu hv hn,
    metric_derivative t r hp hv hu hn, metric_derivative t r hp hn hu hv]
  rw [acceleration_comm p v u, acceleration_comm p n u, acceleration_comm p n v]
  have sym (a b : E) : gForm t r p a b = gForm t r p b a := by
    rw [gForm_apply, gForm_apply, g_symm]
  rw [sym v (Deformation.acceleration p u n)]
  ring

private theorem surface_radial {P : Param → E} (hs : ContDiff ℝ ∞ P)
    (h : ∀ y, unitSphereProduct (P y)) (x i j : Param) :
    radial (P x) (d i (d j P) x) = Deformation.acceleration (P x) (d i P x) (d j P x) := by
  let line := fun s : ℝ ↦ x + s • i
  have h0 : line 0 = x := by simp [line]
  have hl : HasDerivAt line i 0 := by
    simpa [line] using ((hasDerivAt_id' (0 : ℝ)).smul_const i).const_add x
  have hP := (hs.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm
  have hj := ((smooth_d (hs.contDiffAt (x := x)) j).differentiableAt (by simp)).hasFDerivAt
  have hJ := hj.comp_hasDerivAt_of_eq 0 hl h0.symm
  have component {f g : ℝ → Cheeger.Vec} {a b : Cheeger.Vec}
      (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) (hz : ∀ s, dot (f s) (g s) = 0) :
      dot (f 0) b = -dot a (g 0) := by
    have hc : HasDerivAt (fun s ↦ dot (f s) (g s)) 0 0 := by
      simp_rw [hz]
      exact hasDerivAt_const 0 0
    linarith [(Cheeger.derivDot hf hg).unique hc]
  have h₁ := component (Cheeger.derivFst hP) (Cheeger.derivFst hJ)
    (fun s ↦ (surface_tangent (x := line s) hs h j).1)
  have h₂ := component (Cheeger.derivSnd hP) (Cheeger.derivSnd hJ)
    (fun s ↦ (surface_tangent (x := line s) hs h j).2)
  simp only [Function.comp_apply, h0] at h₁ h₂
  exact Prod.ext (congrArg (fun c : ℝ ↦ c • (P x).1) h₁)
    (congrArg (fun c : ℝ ↦ c • (P x).2) h₂)

/-- Lowering the chart acceleration gives the ambient Hessian and first-kind Christoffel term. -/
theorem accel_lower {t r : ℝ} (ha : Admissible t r) {P : Param → E}
    (hs : ContDiff ℝ ∞ P) (h : ∀ y, unitSphereProduct (P y))
    (x i j : Param) {n : E} (hn : tangentAt (P x) n) :
    gForm t r (P x)
      (proj (P x) (d i (d j P) x) +
        gamma (chartMetric t r (P x)) 0 (d i P x) (d j P x)) n =
    gForm t r (P x) (d i (d j P) x) n +
      lower (fderiv ℝ (gForm t r) (P x)) (d i P x) (d j P x) n := by
  rw [map_add, add_apply,
    gamma_lower ha (h x) (surface_tangent hs h i) (surface_tangent hs h j) hn,
    ← surface_radial hs h x i j, proj_apply, map_sub, sub_apply]
  ring

end Hopf.Ambient.Surface
