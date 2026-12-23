import Hopf.Pullback
import Hopf.Torus

/-!
# Angular restriction of the centered stereographic pullback

Each stereographic line through the equator is parametrized with angular speed
`(1 + a^2/4)⁻¹`. Applying both chart velocities to the equatorial metric gives its three
entries at every angular parameter.
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient

private theorem angular_split (p : E) (a b : ℝ) :
    a • Eu p + b • Ev p = (a • cross eC p.1, b • cross eC p.2) := by
  change a • (cross eC p.1, (0 : V3 ℝ)) + b • ((0 : V3 ℝ), cross eC p.2) = _
  simp

private theorem axis_turn (x : V3 ℝ) : cross eC x = (-x.2.1, x.1, 0) := by
  simp [cross, eC]

private theorem axis_height (x : V3 ℝ) : dot eC x = x.2.2 := by simp [dot, eC]

private theorem equator_line (x : V3 ℝ) (hx : dot x x = 1) (hz : dot eC x = 0) (a : ℝ) :
    chart3 x (a • cross eC x) =
      (1 + a^2/4)⁻¹ • ((1 - a^2/4) • x + a • cross eC x) := by
  rw [axis_height] at hz
  have hunit : dot (cross eC x) (cross eC x) = 1 := by
    simpa [dot, axis_turn, hz, add_comm] using hx
  have hd : dot (a • cross eC x) (a • cross eC x) = a^2 := by
    let u := cross eC x
    change dot (scale3 a u) (scale3 a u) = a^2
    rw [dot_scale_right, dot_comm, dot_scale_right, hunit]
    ring
  rw [chart3, hd]

/-- On one sphere, differentiate the actual chart along its angular parameter line. -/
private theorem equator_line_deriv (x : V3 ℝ) (hx : dot x x = 1) (hz : dot eC x = 0) (a : ℝ) :
    HasDerivAt (fun s : ℝ ↦ chart3 x (s • cross eC x))
      ((1 + a^2/4)⁻¹ • cross eC (chart3 x (a • cross eC x))) a := by
  simp_rw [equator_line x hx hz]
  have hid := hasDerivAt_id' a
  have hq : HasDerivAt (fun s : ℝ ↦ s^2/4) (a/2) a := by
    convert (hid.mul hid).div_const 4 using 1
    · funext s
      change s^2/4 = s*s/4
      ring
    · ring
  have h1 := hasDerivAt_const a (1 : ℝ)
  have hd : 1 + a^2/4 ≠ 0 := by positivity
  have hi := (h1.add hq).inv hd
  apply (hi.smul (((h1.sub hq).smul_const x).add (hid.smul_const (cross eC x)))).congr_deriv
  rw [axis_height] at hz
  ext <;> simp [axis_turn, hz] <;> field_simp [hd] <;> ring

private theorem pair_deriv_unique {f : ℝ → E} {t : ℝ} {w : E} {u v : V3 ℝ}
    (h : HasDerivAt f w t) (hu : HasDerivAt (fun s ↦ (f s).1) u t)
    (hv : HasDerivAt (fun s ↦ (f s).2) v t) : w = (u, v) := by
  exact Prod.ext (((hasFDerivAt_fst (𝕜 := ℝ) (p := f t)).comp_hasDerivAt t h).unique hu)
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := f t)).comp_hasDerivAt t h).unique hv)

/-- The two chart velocities at arbitrary angular parameters on the equator. -/
theorem angular_derivatives (p : E) (hp : unitSphereProduct p)
    (hs : zs p = 0) (ht : zt p = 0) (a b : ℝ) :
    let z := a • Eu p + b • Ev p
    fderiv ℝ (chart p) z (Eu p) = (1 + a^2/4)⁻¹ • Eu (chart p z) ∧
    fderiv ℝ (chart p) z (Ev p) = (1 + b^2/4)⁻¹ • Ev (chart p z) := by
  dsimp only
  have smooth : ContDiffAt ℝ ∞ (chart p) (a • Eu p + b • Ev p) :=
    smooth_chart (p := fun _ ↦ p) contDiffAt_const (z := fun y ↦ y) contDiffAt_id
  have hf := (smooth.differentiableAt (by simp)).hasFDerivAt
  have hu : HasDerivAt (fun s : ℝ ↦ s • Eu p + b • Ev p) (Eu p) a := by
    simpa using ((hasDerivAt_id' a).smul_const (Eu p)).add_const (b • Ev p)
  have hv : HasDerivAt (fun s : ℝ ↦ a • Eu p + s • Ev p) (Ev p) b := by
    simpa using ((hasDerivAt_id' b).smul_const (Ev p)).const_add (a • Eu p)
  constructor
  · have h := hf.comp_hasDerivAt a hu
    have hu' := equator_line_deriv p.1 hp.1 hs a
    have hv' := hasDerivAt_const a (chart3 p.2 (b • cross eC p.2))
    have he := pair_deriv_unique h
      (by simpa only [Function.comp_apply, angular_split, chart] using hu')
      (by simpa only [Function.comp_apply, angular_split, chart] using hv')
    simpa [Eu, Ev, chart, show (zero3 : V3 ℝ) = 0 from rfl] using he
  · have h := hf.comp_hasDerivAt b hv
    have hu' := hasDerivAt_const b (chart3 p.1 (a • cross eC p.1))
    have hv' := equator_line_deriv p.2 hp.2 ht b
    have he := pair_deriv_unique h
      (by simpa only [Function.comp_apply, angular_split, chart] using hu')
      (by simpa only [Function.comp_apply, angular_split, chart] using hv')
    simpa [Eu, Ev, chart, show (zero3 : V3 ℝ) = 0 from rfl] using he

/-- The angular block of the first deformation in the fixed centered chart. -/
theorem angular_metric (t : ℝ) (p : E) (hp : unitSphereProduct p)
    (hs : zs p = 0) (ht : zt p = 0) (a b : ℝ) :
    let z := a • Eu p + b • Ev p
    let c := (1 + a^2/4)⁻¹
    let d := (1 + b^2/4)⁻¹
    chartMetric t 0 p z (Eu p) (Eu p) = 9/8 * c^2 ∧
    chartMetric t 0 p z (Eu p) (Ev p) = -3/8 * c*d ∧
    chartMetric t 0 p z (Ev p) (Ev p) = 9/8 * d^2 := by
  let z := a • Eu p + b • Ev p
  let y := chart p z
  have hc : dot (eC : V3 ℝ) eC = 1 := by norm_num [dot, eC]
  let frame := torusFrame p eC hp hc hs ht
  have hu : tangentAt p (Eu p) := frame.hu
  have hv : tangentAt p (Ev p) := frame.hv
  have hz : tangentAt p z := by
    apply tangent_of_radial_zero hp
    simp [z, radial_zero hu, radial_zero hv]
  have heights (x : V3 ℝ) (h : dot eC x = 0) (k : ℝ) :
      dot eC (chart3 x (k • cross eC x)) = 0 := by
    rw [axis_height] at h ⊢
    simp [chart3, axis_turn, h]
  have hys : zs y = 0 := by
    simpa only [y, z, angular_split, chart, zs] using heights p.1 hs a
  have hyt : zt y = 0 := by
    simpa only [y, z, angular_split, chart, zt] using heights p.2 ht b
  obtain ⟨huu, huv, hvv⟩ := initial_equator_entries t y (chart_unit p z hp hz) hys hyt
  obtain ⟨du, dv⟩ := angular_derivatives p hp hs ht a b
  have scale (u v : E) (k l : ℝ) :
      g t 0 y (k • u) (l • v) = l * (k * initial t y u v) := by
    rw [g_smul, g_symm, g_smul, g_symm t 0 y v u, g_initial]
  dsimp only
  rw [chartMetric_tangent t 0 hz hu hu, chartMetric_tangent t 0 hz hu hv,
    chartMetric_tangent t 0 hz hv hv, du, dv]
  change g t 0 y _ _ = _ ∧ g t 0 y _ _ = _ ∧ g t 0 y _ _ = _
  rw [scale, scale, scale, huu, huv, hvv]
  exact ⟨by ring, by ring, by ring⟩

end Hopf.Ambient
