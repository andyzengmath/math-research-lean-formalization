import Hopf.TorusPhase

/-!
# The angular block of the chart metric about an arbitrary unit axis

The sign of the sine coordinate is fixed by the orientation of the common axis.
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient.Deformation

private theorem dot_smul_r (x y : V3 ℝ) (k : ℝ) :
    dot x (k • y) = k * dot x y := dot_scale_right k x y

private theorem dot_smul_l (x y : V3 ℝ) (k : ℝ) :
    dot (k • x) y = k * dot x y := by rw [dot_comm, dot_smul_r, dot_comm y x]

private theorem dot_add_r (x y z : V3 ℝ) :
    dot x (y + z) = dot x y + dot x z := dot_add_right x y z

private theorem dot_add_l (x y z : V3 ℝ) :
    dot (x + y) z = dot x z + dot y z := by
  rw [dot_comm, dot_add_r, dot_comm z x, dot_comm z y]

private theorem turn_pair (m x y : V3 ℝ) :
    dot (cross m x) (cross m y) = dot m m * dot x y - dot m x * dot m y := by
  dsimp [dot, cross]
  ring

private theorem double_turn (m x : V3 ℝ) (hm : dot m m = 1) (hx : dot m x = 0) :
    cross m (cross m x) = -x := by
  have h : cross m (cross m x) = dot m x • m - dot m m • x := by
    ext <;> dsimp [cross, dot] <;> ring
  simpa [hm, hx] using h

private theorem circle_line (m x : V3 ℝ) (hm : dot m m = 1) (hx : dot x x = 1)
    (hn : dot m x = 0) (a : ℝ) :
    chart3 x (a • cross m x) = speed a • ((1 - a^2/4) • x + a • cross m x) := by
  have hd : dot (a • cross m x) (a • cross m x) = a^2 := by
    simp [dot_smul_l, dot_smul_r, turn_pair, hm, hx, hn, sq]
  rw [chart3, hd, speed]

private theorem circle_deriv (m x : V3 ℝ) (hm : dot m m = 1) (hx : dot x x = 1)
    (hn : dot m x = 0) (a : ℝ) :
    HasDerivAt (fun s : ℝ ↦ chart3 x (s • cross m x))
      (speed a • cross m (chart3 x (a • cross m x))) a := by
  simp_rw [circle_line m x hm hx hn]
  have hturn (k l s : ℝ) :
      cross m (k • (l • x + s • cross m x)) =
        k • (l • cross m x + s • cross m (cross m x)) := by
    ext <;> dsimp [cross] <;> ring
  rw [hturn, double_turn m x hm hn]
  unfold speed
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
  apply (hi.smul (((h1.sub hq).smul_const x).add (hid.smul_const (cross m x)))).congr_deriv
  simp only [Pi.inv_apply, Pi.add_apply, Pi.sub_apply, smul_neg, zero_add, zero_sub, one_smul]
  match_scalars <;> field_simp [hd] <;> ring

private theorem torus_split (p : E) (m : V3 ℝ) (a b : ℝ) :
    a • torusU p m + b • torusV p m = (a • cross m p.1, b • cross m p.2) := by
  change a • (cross m p.1, (0 : V3 ℝ)) + b • ((0 : V3 ℝ), cross m p.2) = _
  simp

private theorem derivative_pair {f : ℝ → E} {t : ℝ} {w : E} {u v : V3 ℝ}
    (h : HasDerivAt f w t) (hu : HasDerivAt (fun s ↦ (f s).1) u t)
    (hv : HasDerivAt (fun s ↦ (f s).2) v t) : w = (u, v) := by
  exact Prod.ext (((hasFDerivAt_fst (𝕜 := ℝ) (p := f t)).comp_hasDerivAt t h).unique hu)
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := f t)).comp_hasDerivAt t h).unique hv)

/-- The two angular velocities in the centered chart of a common great-circle torus. -/
theorem torus_derivatives (p : E) (m : V3 ℝ) (hp : unitSphereProduct p)
    (hm : dot m m = 1) (hx : dot m p.1 = 0) (hy : dot m p.2 = 0) (a b : ℝ) :
    let z := a • torusU p m + b • torusV p m
    fderiv ℝ (chart p) z (torusU p m) = speed a • torusU (chart p z) m ∧
    fderiv ℝ (chart p) z (torusV p m) = speed b • torusV (chart p z) m := by
  dsimp only
  have hs : ContDiffAt ℝ ∞ (chart p) (a • torusU p m + b • torusV p m) :=
    smooth_chart (p := fun _ ↦ p) contDiffAt_const (z := fun y ↦ y) contDiffAt_id
  have hf := (hs.differentiableAt (by simp)).hasFDerivAt
  have hu : HasDerivAt (fun s : ℝ ↦ s • torusU p m + b • torusV p m) (torusU p m) a := by
    simpa using ((hasDerivAt_id' a).smul_const (torusU p m)).add_const (b • torusV p m)
  have hv : HasDerivAt (fun s : ℝ ↦ a • torusU p m + s • torusV p m) (torusV p m) b := by
    simpa using ((hasDerivAt_id' b).smul_const (torusV p m)).const_add (a • torusU p m)
  constructor
  · have he := derivative_pair (hf.comp_hasDerivAt a hu)
      (by simpa only [Function.comp_apply, torus_split, chart] using
        circle_deriv m p.1 hm hp.1 hx a)
      (by simpa only [Function.comp_apply, torus_split, chart] using
        hasDerivAt_const a (chart3 p.2 (b • cross m p.2)))
    simpa [torusU, torusV, chart, show (zero3 : V3 ℝ) = 0 from rfl] using he
  · have he := derivative_pair (hf.comp_hasDerivAt b hv)
      (by simpa only [Function.comp_apply, torus_split, chart] using
        hasDerivAt_const b (chart3 p.1 (a • cross m p.1)))
      (by simpa only [Function.comp_apply, torus_split, chart] using
        circle_deriv m p.2 hm hp.2 hy b)
    simpa [torusU, torusV, chart, show (zero3 : V3 ℝ) = 0 from rfl] using he

private theorem circle_phase (x y m : V3 ℝ) (hx : dot x x = 1) (hy : dot y y = 1)
    (hm : dot m m = 1) (hmx : dot m x = 0) (hmy : dot m y = 0) (a b : ℝ) :
    dot (chart3 x (a • cross m x)) (chart3 y (b • cross m y)) =
      phase (dot x y) (dot m (cross x y)) a b := by
  have hu : dot (cross m x) y = dot m (cross x y) := by dsimp [dot, cross]; ring
  have hv : dot x (cross m y) = -dot m (cross x y) := by dsimp [dot, cross]; ring
  simp only [circle_line m x hm hx hmx, circle_line m y hm hy hmy, dot_smul_l, dot_smul_r,
    dot_add_l, dot_add_r, turn_pair, hm, hmx, hmy, hu, hv, phase]
  ring

/-- The pullback at arbitrary angular parameters of the torus determined by the axis. -/
theorem torus_chart_entries (t : ℝ) (p : E) (m : V3 ℝ) (hp : unitSphereProduct p)
    (hm : dot m m = 1) (hx : dot m p.1 = 0) (hy : dot m p.2 = 0) (a b : ℝ) :
    let U := torusU p m
    let V := torusV p m
    let z := a • U + b • V
    let C := dot p.1 p.2
    let S := dot m (cross p.1 p.2)
    let μ := dot eA m
    let ν := dot eB m
    chartMetric t 0 p z U U = 9/8 * (speed a)^2 ∧
      chartMetric t 0 p z U V = mix t μ ν C S a b ∧
      chartMetric t 0 p z V V = (9/8 - t^3*μ^2) * (speed b)^2 := by
  let z := a • torusU p m + b • torusV p m
  let y := chart p z
  let frame := torusFrame p m hp hm hx hy
  have hu : tangentAt p (torusU p m) := frame.hu
  have hv : tangentAt p (torusV p m) := frame.hv
  have hz : tangentAt p z := by
    apply tangent_of_radial_zero hp
    simp [z, radial_zero hu, radial_zero hv]
  have perp (x : V3 ℝ) (h : dot m x = 0) (k : ℝ) :
      dot m (chart3 x (k • cross m x)) = 0 := by
    have hc : dot m (cross m x) = 0 := by dsimp [dot, cross]; ring
    simp [chart3, dot_smul_r, dot_add_r, h, hc]
  have hys : dot m y.1 = 0 := by
    simpa only [y, z, torus_split, chart] using perp p.1 hx a
  have hyt : dot m y.2 = 0 := by
    simpa only [y, z, torus_split, chart] using perp p.2 hy b
  have hc : dot y.1 y.2 = phase (dot p.1 p.2) (dot m (cross p.1 p.2)) a b := by
    simpa only [y, z, torus_split, chart] using circle_phase p.1 p.2 m hp.1 hp.2 hm hx hy a b
  obtain ⟨huu, huv, hvv⟩ := initial_torus_entries t y m (chart_unit p z hp hz) hm hys hyt
  obtain ⟨du, dv⟩ := torus_derivatives p m hp hm hx hy a b
  have scale (u v : E) (k l : ℝ) :
      g t 0 y (k • u) (l • v) = l * (k * initial t y u v) := by
    rw [g_smul, g_symm, g_smul, g_symm t 0 y v u, g_initial]
  dsimp only
  rw [chartMetric_tangent t 0 hz hu hu, chartMetric_tangent t 0 hz hu hv,
    chartMetric_tangent t 0 hz hv hv, du, dv]
  change g t 0 y _ _ = _ ∧ g t 0 y _ _ = _ ∧ g t 0 y _ _ = _
  rw [scale, scale, scale, huu, huv, hvv, hc, mix]
  exact ⟨by ring, by ring, by ring⟩

/-- The cosine and oriented sine of the anchor phase lie on the unit circle. -/
theorem phase_unit {p : E} {m : V3 ℝ} (hp : unitSphereProduct p) (hm : dot m m = 1)
    (hx : dot m p.1 = 0) (hy : dot m p.2 = 0) :
    (dot p.1 p.2)^2 + (dot m (cross p.1 p.2))^2 = 1 := by
  have gram (x y : V3 ℝ) :
      (dot m (cross x y))^2 = dot m m * (dot x x * dot y y - (dot x y)^2) +
        2 * dot m x * dot m y * dot x y - dot x x * (dot m y)^2 - dot y y * (dot m x)^2 := by
    dsimp [dot, cross]
    ring
  rw [gram, hx, hy, hm, hp.1, hp.2]
  ring

end Hopf.Ambient.Deformation
