import Hopf.RemarkMetrics
import Hopf.DisplacementMirror

/-!
# Equatorial reflection of the auxiliary paths
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Cheeger.Parametric Deformation

private def flip (a : Vec) : Vec := (a.1, a.2.1, -a.2.2)

private theorem mirror_pair (p : E) : mirror p = (flip p.1, flip p.2) := rfl

theorem mirror_eq_reflect : mirror = reflect eC := by
  have h (a : Vec) : flip a = reflect3 eC a := by
    ext <;> simp [flip, reflect3_apply, dot, eC]
    ring
  exact ContinuousLinearMap.ext fun p ↦ Prod.ext (h p.1) (h p.2)

private theorem unit_eC : dot (eC : Vec) eC = 1 := by norm_num [dot, eC]

private theorem half_mirror (p u v : E) :
    half (mirror p) (mirror u) (mirror v) = half p u v := by
  change 1/2 * metric 1 (mirror p) (mirror u) (mirror v) = 1/2 * metric 1 p u v
  rw [mirror_eq_reflect, metric_reflect (by norm_num) unit_eC]

private theorem cross_flip (a b : Vec) :
    cross (flip a) (flip b) = -flip (cross a b) := by
  ext <;> simp [flip, cross] <;> ring

private theorem zero_flip : (0 : Vec) = -flip 0 := by ext <;> simp [flip]

private theorem rotateX_flip (p : E) (a : Vec) :
    rotateX (mirror p) (flip a) = -mirror (rotateX p a) :=
  Prod.ext (cross_flip a p.1) zero_flip

private theorem rotateY_flip (p : E) (a : Vec) :
    rotateY (mirror p) (flip a) = -mirror (rotateY p a) :=
  Prod.ext zero_flip (cross_flip a p.2)

private theorem symProd_mirror (p V W u v : E) :
    symProd (mirror p) (-mirror V) (-mirror W) (mirror u) (mirror v) =
      symProd p V W u v := by
  simp [symProd_apply, half_mirror]

private theorem mode_mirror (a : Vec) (p u v : E) :
    mode (flip a) (mirror p) (mirror u) (mirror v) = mode a p u v := by
  change symProd _ (rotateX _ (flip p.2)) (rotateY _ (flip a)) _ _ +
      symProd _ (rotateX _ (flip a)) (rotateY _ (flip p.1)) _ _ = _
  rw [rotateX_flip, rotateY_flip, rotateX_flip, rotateY_flip,
    symProd_mirror, symProd_mirror]
  rfl

private theorem flip_eA : flip eA = eA := by simp [flip, eA]
private theorem flip_eB : flip eB = eB := by simp [flip, eB]

private theorem antipodeX_mirror (p : E) : antipodeX (mirror p) = mirror (antipodeX p) := by
  ext <;> simp [antipodeX, mirror_pair, flip]

private theorem antipodeY_mirror (p : E) : antipodeY (mirror p) = mirror (antipodeY p) := by
  ext <;> simp [antipodeY, mirror_pair, flip]

private theorem bendModes_mirror (J : E →L[ℝ] E) (hJ : ∀ p, J (mirror p) = mirror (J p))
    (p u v : E) : bendModes J (mirror p) (mirror u) (mirror v) = bendModes J p u v := by
  have hA := mode_mirror eA
  have hB := mode_mirror eB
  rw [flip_eA] at hA
  rw [flip_eB] at hB
  change mode eA _ _ _ + mode eB (J (mirror p)) (J (mirror u)) (J (mirror v)) = _
  rw [hJ, hJ, hJ, hA, hB]
  rfl

private theorem orbit_flip (p : E) (a : Vec) :
    orbit (mirror p) (flip a) = -mirror (orbit p a) := by
  simp only [orbit, mirror_pair, cross_flip]
  rfl

private theorem rotationSq_mirror (a : Vec) (p u v : E) :
    rotationSq (flip a) (mirror p) (mirror u) (mirror v) = rotationSq a p u v := by
  simp [rotationSq_apply, orbit_flip, half_mirror]

private theorem correction_mirror (f : ℝ → ℝ) (p u v : E) :
    correction f (mirror p) (mirror u) (mirror v) = correction f p u v := by
  have hA := rotationSq_mirror eA
  have hB := rotationSq_mirror eB
  rw [flip_eA] at hA
  rw [flip_eB] at hB
  have hdot : dot (mirror p).1 (mirror p).2 = dot p.1 p.2 := by simp [mirror_pair, dot, flip]
  simp [correction, hA, hB, hdot]

theorem direct_mirror (s : ℝ) (p u v : E) :
    direct s (mirror p) (mirror u) (mirror v) = direct s p u v := by
  simp [direct, half_mirror, bendModes_mirror _ antipodeX_mirror, correction_mirror]

theorem wulle_mirror (s : ℝ) (p u v : E) :
    wulle s (mirror p) (mirror u) (mirror v) = wulle s p u v := by
  simp [wulle, half_mirror, bendModes_mirror _ antipodeY_mirror, correction_mirror]

theorem chartOf_mirror {g : Auxiliary.Field} {s : ℝ}
    (hmir : ∀ p u v, g s (mirror p) (mirror u) (mirror v) = g s p u v) (p z u v : E) :
    chartOf g s (mirror p) (mirror z) (mirror u) (mirror v) = chartOf g s p z u v := by
  have pos (a b : E) : position (mirror a) (mirror b) = mirror (position a b) := by
    simp only [mirror_eq_reflect, position, proj_reflect unit_eC, chart_reflect unit_eC]
  have vel (a b c : E) : velocity (mirror a) (mirror b) (mirror c) = mirror (velocity a b c) := by
    simpa only [mirror_eq_reflect] using velocity_reflect unit_eC a b c
  have rad (a b : E) : radial (mirror a) (mirror b) = mirror (radial a b) := by
    have eq (x y : E) : radial x y = y - proj x y := by rw [proj_apply, sub_sub_cancel]
    simp only [eq, proj_mirror, map_sub]
  have pair (a b : E) : dot6 (mirror a) (mirror b) = dot6 a b := by
    simpa only [mirror_eq_reflect] using dot6_reflect unit_eC a b
  have entry (q w a b : E) : chartOf g s q w a b =
      g s (position q w) (velocity q w a) (velocity q w b) +
        1/3 * dot6 (radial q a) (radial q b) := rfl
  simp only [entry, pos, vel, hmir, rad, pair]

/-- Sectional curvature in the auxiliary chart of a frame. -/
def frameSec (g : Auxiliary.Field) (s : ℝ) (x : Frame ℝ) : ℝ :=
  let H := chartOf g s x.p
  curvNum (H 0) (fderiv ℝ (fderiv ℝ H) 0) (gamma H 0) x.u x.v / areaSq (H 0) x.u x.v

theorem reflected_section {g : Auxiliary.Field} {s : ℝ}
    (hmir : ∀ p u v, g s (mirror p) (mirror u) (mirror v) = g s p u v)
    (hsm : ∀ p : E, unitSphereProduct p → ContDiff ℝ ∞ (chartOf g s p))
    (hpos : ∀ p : E, unitSphereProduct p → Positive (chartOf g s p 0))
    {x y : Frame ℝ} (he : columns y = reflectColumns (columns x)) :
    frameSec g s y = frameSec g s x := by
  have hp : y.p = mirror x.p := congrArg Prod.fst he
  have hu : y.u = mirror x.u := congrArg (fun q : Columns ↦ q.2.1) he
  have hv : y.v = mirror x.v := congrArg (fun q : Columns ↦ q.2.2) he
  let H := chartOf g s x.p
  let K := chartOf g s y.p
  have pull (z a b : E) : K (mirror z) (mirror a) (mirror b) = H z a b := by
    simpa only [K, H, hp] using chartOf_mirror hmir x.p z a b
  have num := curvNum_linear_pullback mirror pull (hsm _ x.hp) (hsm _ y.hp)
    mirror_involutive (hpos _ y.hp).invertible x.u x.v
  have pair (a b : E) : K 0 (mirror a) (mirror b) = H 0 a b := by
    simpa only [map_zero] using pull 0 a b
  change curvNum (K 0) (fderiv ℝ (fderiv ℝ K) 0) (gamma K 0) y.u y.v / areaSq (K 0) y.u y.v =
    curvNum (H 0) (fderiv ℝ (fderiv ℝ H) 0) (gamma H 0) x.u x.v / areaSq (H 0) x.u x.v
  simp only [hu, hv, num, areaSq, pair]

end Hopf.Ambient.Reduction.Auxiliary
