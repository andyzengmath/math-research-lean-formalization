import Hopf.Angular
import Hopf.Variation
import Hopf.ChartRegularity

/-!
# Angular restriction at the diagonal pair of second coordinate axes

On the angular slice the perturbation changes only the first diagonal entry. Along the
second angular coordinate its change has an exact quadratic factor with a smooth coefficient.
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient

attribute [local irreducible] chartMetric g initial pTerm qTerm

private abbrev axisPoint : E := (eB, eB)

private theorem axis_unit : unitSphereProduct axisPoint := by
  constructor <;> norm_num [axisPoint, eB, dot]

private theorem axis_heights : zs axisPoint = 0 ∧ zt axisPoint = 0 := by
  simp [zs, zt, dot, eB, eC]

private theorem equator_change (t r : ℝ) (y u v : E) (hs : zs y = 0) (ht : zt y = 0) :
    g t r y u v = g t 0 y u v + r^2 * qTerm t y u v := by
  rw [g_initial, g, deformed, pTerm_eq_zero_of_heights t y _ hs ht u v]
  simp

private theorem angular_entries (t r a b : ℝ) :
    let p := axisPoint
    let u := Eu p
    let v := Ev p
    let z := a • u + b • v
    let y := chart p z
    let c := (1 + a^2/4)⁻¹
    let K := chartMetric t r p z
    let H := chartMetric t 0 p z
    K u v = H u v ∧ K v v = H v v ∧
      K u u = H u u + r^2 * c^2 * (initial t y (L y) (L y) - t^3 * (dot eA y.2)^2) := by
  let z := a • Eu axisPoint + b • Ev axisPoint
  let y := chart axisPoint z
  obtain ⟨hu, hv, _⟩ := koszul_fields_tangent axisPoint axis_unit
  have hz : tangentAt axisPoint z := by
    apply tangent_of_radial_zero axis_unit
    simp [z, radial_zero hu, radial_zero hv]
  have hy := chart_unit axisPoint z axis_unit hz
  have heights : zs y = 0 ∧ zt y = 0 := by
    simp [y, z, chart, chart3, Eu, Ev, zs, zt, cross, dot, zero3, eB, eC, smul_eq_mul]
  obtain ⟨duu, duv, dvv⟩ := qTerm_equator_entries t y hy heights.1 heights.2
  obtain ⟨du, dv⟩ := angular_derivatives axisPoint axis_unit axis_heights.1 axis_heights.2 a b
  have scale (k s l : ℝ) (U V : E) :
      g t k y (s • U) (l • V) = l * (s * g t k y U V) := by
    rw [g_smul, g_symm t k y (s • U) V, g_smul, g_symm t k y V U]
  have pair (u v U V : E) (s l : ℝ) (ht₁ : tangentAt axisPoint u) (ht₂ : tangentAt axisPoint v)
      (h₁ : fderiv ℝ (chart axisPoint) z u = s • U)
      (h₂ : fderiv ℝ (chart axisPoint) z v = l • V) :
      chartMetric t r axisPoint z u v = chartMetric t 0 axisPoint z u v +
        r^2 * (s*l) * qTerm t y U V := by
    rw [chartMetric_tangent t r hz ht₁ ht₂, chartMetric_tangent t 0 hz ht₁ ht₂, h₁, h₂]
    change g t r y _ _ = g t 0 y _ _ + _
    rw [scale, scale, equator_change t r y U V heights.1 heights.2]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simpa only [duv, mul_zero, add_zero] using pair _ _ (Eu y) (Ev y) _ _ hu hv du dv
  · simpa only [dvv, mul_zero, add_zero] using pair _ _ (Ev y) (Ev y) _ _ hv hv dv dv
  · simpa only [duu, sq] using pair _ _ (Eu y) (Eu y) _ _ hu hu du du

private def axisSpeed (b : ℝ) : ℝ := (1 + b^2/4)⁻¹

private theorem axis_rotation (b : ℝ) :
    let y := chart axisPoint (b • Ev axisPoint)
    L y = (b * axisSpeed b) • Nt axisPoint ∧ dot eA y.2 = -(b * axisSpeed b) := by
  constructor
  · ext <;>
      simp [axisSpeed, chart, chart3, Ev, L, orbit, Nt, zt, eB, eC, cross, dot,
        zero3, sub3, scale3, smul_eq_mul, sq]
    ring
  · simp [axisSpeed, chart, chart3, Ev, eA, eB, eC, cross, dot, zero3, smul_eq_mul,
      sq]
    ring

private theorem initial_scale_sq (t s : ℝ) (y n : E) :
    initial t y (s • n) (s • n) = s^2 * initial t y n n := by
  rw [← g_initial t y (s • n) (s • n), g_smul, g_symm t 0 y (s • n) n, g_smul, g_initial]
  ring

/-- The angular restriction of the full chart metric at the diagonal pair `(eB, eB)`. -/
theorem axis_angular_change (t r : ℝ) :
    let p : E := (eB, eB)
    let H := chartMetric t 0 p
    let K := chartMetric t r p
    let u := Eu p
    let v := Ev p
    let N := Nt p
    (∀ a b : ℝ, K (a • u + b • v) v u = H (a • u + b • v) v u) ∧
    (∀ a b : ℝ, K (a • u + b • v) u v = H (a • u + b • v) u v) ∧
    (∀ a b : ℝ, K (a • u + b • v) v v = H (a • u + b • v) v v) ∧
    ∃ F : ℝ → ℝ, ContDiffAt ℝ ∞ F 0 ∧
      F 0 = r^2 * (H 0 N N - t^3) ∧
      ∀ b : ℝ, K (b • v) u u = H (b • v) u u + b^2 * F b := by
  let N := Nt axisPoint
  let y := fun b : ℝ ↦ chart axisPoint (b • Ev axisPoint)
  let F := fun b : ℝ ↦ r^2 * (axisSpeed b)^2 * (initial t (y b) N N - t^3)
  refine ⟨?_, fun a b ↦ (angular_entries t r a b).1,
    fun a b ↦ (angular_entries t r a b).2.1, F, ?_, ?_, ?_⟩
  · intro a b
    rw [chartMetric_symm t r _ _ (Ev axisPoint), chartMetric_symm t 0 _ _ (Ev axisPoint)]
    exact (angular_entries t r a b).1
  · have hs : ContDiffAt ℝ ∞ axisSpeed 0 := by
      unfold axisSpeed
      fun_prop (disch := norm_num)
    have hy : ContDiffAt ℝ ∞ y 0 :=
      smooth_chart contDiffAt_const (contDiffAt_id.smul contDiffAt_const)
    have hd : denominator (y 0) ≠ 0 := by
      simpa [y] using (denominator_pos axisPoint axis_unit).ne'
    have hI := smooth_initial (t := fun _ : ℝ ↦ t) contDiffAt_const hy
      (u := fun _ ↦ N) contDiffAt_const (v := fun _ ↦ N) contDiffAt_const hd
    exact (contDiffAt_const.mul (hs.pow 2)).mul (hI.sub contDiffAt_const)
  · have hN := (koszul_fields_tangent axisPoint axis_unit).2.2.2.1
    simp [F, y, axisSpeed, N, chartMetric_at_center t 0 hN hN, g_initial]
  · intro b
    have h := (angular_entries t r 0 b).2.2
    simp only [zero_smul, zero_add, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, inv_one,
      one_pow, mul_one] at h
    obtain ⟨hL, hA⟩ := axis_rotation b
    rw [h, hL, hA, initial_scale_sq]
    dsimp only [F, y, N]
    ring

end Hopf.Ambient
