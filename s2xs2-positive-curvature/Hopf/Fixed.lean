import Hopf.Reflection
import Hopf.Pullback
import Hopf.Analysis

/-!
# Reflection in the centered chart

Simultaneous equatorial reflection transports the centered chart metric for `r` to that for
`-r`. Along the equatorial torus its fixed tangent vectors are angular in each sphere factor.
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient

private def flipHeight : V3 ℝ →ₗ[ℝ] V3 ℝ where
  toFun x := (x.1, x.2.1, -x.2.2)
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' a x := by ext <;> simp

private theorem flipHeight_pair (x y : V3 ℝ) :
    dot (flipHeight x) (flipHeight y) = dot x y := by
  simp [dot, flipHeight]

private theorem radial_mirror (p u : E) :
    radial (mirror p) (mirror u) = mirror (radial p u) := by
  change (dot (flipHeight p.1) (flipHeight u.1) • flipHeight p.1,
      dot (flipHeight p.2) (flipHeight u.2) • flipHeight p.2) =
    (flipHeight (dot p.1 u.1 • p.1), flipHeight (dot p.2 u.2 • p.2))
  simp only [flipHeight_pair, map_smul]

theorem proj_mirror (p u : E) : proj (mirror p) (mirror u) = mirror (proj p u) := by
  rw [proj_apply, proj_apply, radial_mirror, map_sub]

private theorem chart3_flipHeight (x z : V3 ℝ) :
    chart3 (flipHeight x) (flipHeight z) = flipHeight (chart3 x z) := by
  simp only [chart3, flipHeight_pair, map_smul, map_add]

private theorem chart_mirror (p z : E) : chart (mirror p) (mirror z) = mirror (chart p z) :=
  Prod.ext (chart3_flipHeight p.1 z.1) (chart3_flipHeight p.2 z.2)

theorem roundtrip_mirror (p y : E) :
    chart (mirror p) (chartInv (mirror p) (mirror y)) = mirror (chart p (chartInv p y)) := by
  have h (a b : V3 ℝ) :
      chartInv3 (flipHeight a) (flipHeight b) = flipHeight (chartInv3 a b) := by
    simp only [chartInv3, flipHeight_pair, map_smul, map_sub]
  have e : chartInv (mirror p) (mirror y) = mirror (chartInv p y) :=
    Prod.ext (h p.1 y.1) (h p.2 y.2)
  rw [e, chart_mirror]

private theorem chart_fderiv_mirror (p z u : E) :
    fderiv ℝ (chart (mirror p)) (mirror z) (mirror u) = mirror (fderiv ℝ (chart p) z u) := by
  have hd (x y : E) : DifferentiableAt ℝ (chart x) y :=
    (smooth_chart (p := fun _ ↦ x) contDiffAt_const (z := fun w ↦ w) contDiffAt_id
      (x := y)).differentiableAt (by simp)
  have he : chart (mirror p) ∘ mirror = mirror ∘ chart p := funext (chart_mirror p)
  have h := congrArg (fun f : E → E ↦ fderiv ℝ f z) he
  rw [fderiv_comp z (hd (mirror p) (mirror z)) mirror.differentiableAt,
    fderiv_comp z mirror.differentiableAt (hd p z), mirror.fderiv, mirror.fderiv] at h
  exact DFunLike.congr_fun h u

private theorem velocity_mirror (p z u : E) :
    velocity (mirror p) (mirror z) (mirror u) = mirror (velocity p z u) := by
  simp only [velocity, ContinuousLinearMap.comp_apply, proj_mirror, chart_fderiv_mirror]

attribute [local irreducible] chartMetric g

/-- Reflection transports the full chart metric, including its constant radial summand. -/
theorem chartMetric_mirror (t r : ℝ) (p : E) (hp : unitSphereProduct p) (z u v : E) :
    chartMetric t (-r) (mirror p) (mirror z) (mirror u) (mirror v) =
      chartMetric t r p z u v := by
  have hy := chart_unit p (proj p z) hp (proj_tangent hp z)
  have hdot (a b : E) : dot6 (mirror a) (mirror b) = dot6 a b :=
    congrArg₂ (· + ·) (flipHeight_pair a.1 b.1) (flipHeight_pair a.2 b.2)
  simp only [chartMetric_apply, chartPair, proj_mirror, chart_mirror, velocity_mirror,
    g_mirror t r _ hy, radial_mirror, hdot]

/-- Reflection fixes the first angular vector at every ambient pair. -/
theorem mirror_Eu (p : E) : mirror (Eu p) = Eu p := by
  apply (mirror_fixed_iff _).2
  simp [Eu, zs, zt, eC, dot, cross, zero3]

/-- Reflection fixes the second angular vector at every ambient pair. -/
theorem mirror_Ev (p : E) : mirror (Ev p) = Ev p := by
  apply (mirror_fixed_iff _).2
  simp [Ev, zs, zt, eC, dot, cross, zero3]

private theorem equatorial_component (x w : V3 ℝ) (hx : dot x x = 1) (hperp : dot x w = 0)
    (hz : x.2.2 = 0) (hw : w.2.2 = 0) :
    w = (x.1 * w.2.1 - x.2.1 * w.1) • cross eC x := by
  simp only [dot, hz, zero_mul, add_zero] at hx hperp
  apply Prod.ext
  · simp [cross, eC]
    linear_combination x.1 * hperp - w.1 * hx
  · apply Prod.ext
    · simp [cross, eC]
      linear_combination x.2.1 * hperp - w.2.1 * hx
    · simp [cross, eC, hw]

/-- A fixed tangent vector at a point of the equatorial torus is a sum of angular vectors. -/
theorem fixed_angular (p : E) (hp : unitSphereProduct p) (hs : zs p = 0) (ht : zt p = 0)
    (u : E) (hu : tangentAt p u) (hm : mirror u = u) :
    ∃ a b : ℝ, u = a • Eu p + b • Ev p := by
  obtain ⟨hus, hut⟩ := (mirror_fixed_iff u).1 hm
  simp only [zs, zt, dot, eC, one_mul, zero_mul, zero_add] at hs ht hus hut
  let speed (x w : V3 ℝ) := x.1 * w.2.1 - x.2.1 * w.1
  refine ⟨speed p.1 u.1, speed p.2 u.2, Prod.ext ?_ ?_⟩
  · change u.1 = speed p.1 u.1 • cross eC p.1 + speed p.2 u.2 • (0 : V3 ℝ)
    rw [smul_zero, add_zero]
    exact equatorial_component p.1 u.1 hp.1 hu.1 hs hus
  · change u.2 = speed p.1 u.1 • (0 : V3 ℝ) + speed p.2 u.2 • cross eC p.2
    rw [smul_zero, zero_add]
    exact equatorial_component p.2 u.2 hp.2 hu.2 ht hut

end Hopf.Ambient
