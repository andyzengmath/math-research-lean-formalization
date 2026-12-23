import Hopf.RemarkAngular
import Hopf.AreaRank
import Hopf.SurfaceEntry

/-!
# The angular connection of an auxiliary metric

At a common torus, the chart's constant radial block forces the connection to be tangent.
Reflection and a locally constant angular metric then force its angular values to vanish.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Cheeger.Parametric

private theorem chartOf_radial (g : Field) (t : ℝ) {p : E} (hp : unitSphereProduct p)
    (y u v : E) :
    chartOf g t p y u (radial p v) = 1/3 * dot6 (radial p u) (radial p v) := by
  change g t _ (velocity p y u) (velocity p y (radial p v)) +
    1/3 * dot6 (radial p u) (radial p (radial p v)) = _
  rw [radial_radial hp, velocity, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, proj_radial hp, map_zero, map_zero, zero_add]

private theorem chartOf_connection {g : Field} {t : ℝ} {p : E} (hp : unitSphereProduct p)
    (hsm : ContDiff ℝ ∞ (chartOf g t p)) (y u v : E) (hi : (chartOf g t p y).IsInvertible) :
    tangentAt p (gamma (chartOf g t p) y u v) := by
  let H := chartOf g t p
  let G := gamma H y u v
  have hd := hsm.differentiable (by simp)
  have slot (w a : E) : fderiv ℝ H y w a (radial p G) = 0 := by
    rw [← form_derivative (hd y)]
    simp_rw [chartOf_radial g t hp]
    rw [fderiv_const_apply, zero_apply]
  have constant : H ∘ proj p = H := by
    funext x
    simp only [Function.comp_apply, H, chartOf, position, velocity, proj_eq (proj_tangent hp x)]
  have dir : fderiv ℝ H y (radial p G) = 0 := by
    have h := (hd (proj p y)).hasFDerivAt.comp y (proj p).hasFDerivAt
    rw [constant] at h
    rw [h.fderiv, ContinuousLinearMap.comp_apply, proj_radial hp, map_zero]
  have hv : H y G (radial p G) = 0 := by
    change H y (christoffel (H y) (fderiv ℝ H y) u v) (radial p G) = 0
    rw [christoffel_lower hi, lower_apply, slot, slot, dir, zero_apply, zero_apply]
    norm_num
  rw [chartOf_radial g t hp] at hv
  apply tangent_of_radial_zero hp
  by_contra hn
  exact (mul_pos (by norm_num : (0 : ℝ) < 1/3) (dot6_self_pos _ hn)).ne' hv

private theorem angular_of_tangent_aligned {z : Anchor} (hz : z ∈ anchors) {w : E}
    (ht : tangentAt z.1 w) (ha : aligned z.2 w) : ∃ k, w = angularVector z k := by
  have x := orthogonal_expansion hz.2.1 hz.1.1 hz.2.2.1 ha.1
  have y := orthogonal_expansion hz.2.1 hz.1.2 hz.2.2.2 ha.2
  rw [ht.1, zero_smul, zero_add] at x
  rw [ht.2, zero_smul, zero_add] at y
  exact ⟨(dot (cross z.2 z.1.1) w.1, dot (cross z.2 z.1.2) w.2), Prod.ext x.symm y.symm⟩

private theorem angular_first {H : E → Form} {z : Anchor} {Q : Surface.Param → E}
    (hsm : ContDiff ℝ ∞ H) (hs : ContDiffAt ℝ ∞ Q 0) (hq : Q 0 = 0)
    (hd : ∀ i, Surface.d i Q 0 = angularVector z i)
    (hdd : ∀ i j, Surface.d i (Surface.d j Q) 0 = 0)
    (hi : ∀ i j, Surface.entry (H ∘ Q) Q i j =ᶠ[𝓝 0] fun _ ↦ angularBase i j)
    (k i j : Surface.Param) :
    fderiv ℝ H 0 (angularVector z k) (angularVector z i) (angularVector z j) = 0 := by
  have hH := hsm.differentiable (by simp) (Q 0)
  have hQ := hs.differentiableAt (by simp)
  have h := Surface.d_congr (hi i j) k
  unfold Surface.entry at h
  rw [Surface.d_pair (hH.comp 0 hQ)
    ((Surface.smooth_d hs i).differentiableAt (by simp))
    ((Surface.smooth_d hs j).differentiableAt (by simp)), Surface.d_chain hH hQ] at h
  rw [hdd, hdd, hd, hd, hd, hq] at h
  simpa only [map_zero, zero_apply, add_zero, Surface.d, fderiv_const_apply] using h

/-- On the common torus, local constancy in angular parameters and reflection invariance
annihilate the angular Christoffel vectors of the centered auxiliary metric. -/
theorem angular_gamma_zero {g : Field} {t : ℝ} {z : Anchor} (hz : z ∈ anchors)
    (hsm : ContDiff ℝ ∞ (chartOf g t z.1)) (hpos : Positive (chartOf g t z.1 0))
    (href : ∀ y u v, chartOf g t z.1 (reflect z.2 y) (reflect z.2 u) (reflect z.2 v) =
      chartOf g t z.1 y u v)
    {Q : Surface.Param → E} (hs : ContDiffAt ℝ ∞ Q 0) (hq : Q 0 = 0)
    (hd : ∀ i, Surface.d i Q 0 = angularVector z i)
    (hdd : ∀ i j, Surface.d i (Surface.d j Q) 0 = 0)
    (hi : ∀ i j, Surface.entry (chartOf g t z.1 ∘ Q) Q i j =ᶠ[𝓝 0] fun _ ↦ angularBase i j) :
    ∀ i j, gamma (chartOf g t z.1) 0 (angularVector z i) (angularVector z j) = 0 := by
  intro i j
  let H := chartOf g t z.1
  let W := gamma H 0 (angularVector z i) (angularVector z j)
  have fixed (k : Surface.Param) : reflect z.2 (angularVector z k) = angularVector z k := by
    apply (reflect_fixed_iff hz.2.1 _).2
    have h (x : Vec) : dot z.2 (cross z.2 x) = 0 := by dsimp [dot, cross]; ring
    simp [aligned, angularVector, torusVector, dot_scale_right, h]
  have e := gamma_linear_pullback (reflect z.2) href hsm hsm (reflect_involutive hz.2.1)
    hpos.invertible (angularVector z i) (angularVector z j)
  rw [fixed i, fixed j] at e
  have ht : tangentAt z.1 W := chartOf_connection hz.1 hsm 0 _ _ hpos.invertible
  obtain ⟨k, hw⟩ := angular_of_tangent_aligned hz ht ((reflect_fixed_iff hz.2.1 _).1 e.symm)
  have first := angular_first hsm hs hq hd hdd hi
  have orth : H 0 W (angularVector z k) = 0 := by
    change H 0 (christoffel (H 0) (fderiv ℝ H 0) _ _) (angularVector z k) = 0
    rw [christoffel_lower hpos.invertible, lower_apply, first, first, first]
    norm_num
  change W = 0
  by_contra hn
  exact (hpos W hn).ne' ((congrArg (H 0 W) hw).trans orth)

end Hopf.Ambient.Reduction.Auxiliary
