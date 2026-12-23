import Hopf.Reflection
import Hopf.Equator

/-! # The inverse metric on the normal covectors of a great-circle torus -/

noncomputable section

namespace Hopf.Ambient.Deformation

attribute [local irreducible] chartMetric

private theorem chartMetric_cometric_tangent {p n : E} (hp : unitSphereProduct p)
    (hn : tangentAt p n) (w : E) :
    chartMetric 0 0 p 0 (cometricOp p n) w = dot6 n w := by
  have ht := cometricOp_tangent p n hn
  have hr : dot6 n (radial p w) = 0 := by
    change dot n.1 (scale3 (dot p.1 w.1) p.1) + dot n.2 (scale3 (dot p.2 w.2) p.2) = 0
    simp only [dot_scale_right, dot_comm n.1 p.1, dot_comm n.2 p.2, hn.1, hn.2,
      mul_zero, add_zero]
  have sub (x y : E) : dot6 n (x - y) = dot6 n x - dot6 n y := by
    simp only [dot6, dot, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [chartMetric_zero, proj_eq ht, radial_zero ht, g_origin, star, starOp_cometricOp p hp,
    proj_apply, sub, hr, sub_zero]
  simp [dot6, dot]

/-- Pair two covectors supported on the common unit normal, after raising their indices
with the background chart metric at its center. -/
theorem normal_pairing {p : E} {m : V3 ℝ}
    (hp : unitSphereProduct p) (hm : dot m m = 1)
    (hx : dot m p.1 = 0) (hy : dot m p.2 = 0)
    {u v : E} {a b c d : ℝ}
    (hu : ∀ w, chartMetric 0 0 p 0 u w = a * dot m w.1 + b * dot m w.2)
    (hv : ∀ w, chartMetric 0 0 p 0 v w = c * dot m w.1 + d * dot m w.2) :
    chartMetric 0 0 p 0 u v = a*c + b*d + (dot p.1 p.2)/3 * (a*d + b*c) := by
  let ns : E := (m, zero3)
  let nt : E := (zero3, m)
  have dz (x : V3 ℝ) : dot zero3 x = 0 := by simp [dot, zero3]
  have hs : tangentAt p ns := ⟨(dot_comm _ _).trans hx, (dot_comm _ _).trans (dz _)⟩
  have ht : tangentAt p nt := ⟨(dot_comm _ _).trans (dz _), (dot_comm _ _).trans hy⟩
  have ds (w : E) : dot6 ns w = dot m w.1 := by simp [ns, dot6, dz]
  have dt (w : E) : dot6 nt w = dot m w.2 := by simp [nt, dot6, dz]
  have inj : Function.Injective (chartMetric 0 0 p 0) := by
    obtain ⟨e, he⟩ := (@chartMetric_positive 0 0 admissible_zero p hp).invertible
    rw [← he]
    exact e.injective
  have raised : v = c • cometricOp p ns + d • cometricOp p nt := by
    apply inj
    apply ContinuousLinearMap.ext
    intro w
    rw [map_add, map_smul, map_smul]
    change chartMetric 0 0 p 0 v w = c * chartMetric 0 0 p 0 (cometricOp p ns) w +
      d * chartMetric 0 0 p 0 (cometricOp p nt) w
    rw [hv, chartMetric_cometric_tangent hp hs, chartMetric_cometric_tangent hp ht, ds, dt]
  obtain ⟨hss, hst, hts, htt⟩ := cometric_torus_normal_entries p m hp hm hx hy
  rw [raised, map_add, map_smul, map_smul, hu, hu]
  simp only [smul_eq_mul, ← ds, ← dt]
  change c * (a * dot6 ns (cometricOp p ns) + b * dot6 nt (cometricOp p ns)) +
    d * (a * dot6 ns (cometricOp p nt) + b * dot6 nt (cometricOp p nt)) = _
  rw [hss, hst, hts, htt]
  ring

end Hopf.Ambient.Deformation
