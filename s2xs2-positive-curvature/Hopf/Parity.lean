import Hopf.Fixed
import Hopf.Isometry
import Hopf.Sheared

/-!
# The linear coefficient on the distinguished torus

Geometric reflection exchanges r with -r and conjugates the plane change.
Consequently the translated curvature is even at each equatorial frame.
-/

noncomputable section
open scoped ContDiff Topology

namespace Hopf.Ambient

attribute [local irreducible] chartMetric gForm

def equatorFrame (p : E) (hp : unitSphereProduct p) (hs : zs p = 0) (ht : zt p = 0) :
    Frame ℝ :=
  torusFrame p eC hp (by norm_num [dot, eC]) hs ht

theorem sectionValue_mirror {t r : ℝ} (h : Admissible t (-r))
    (p : E) (hp : unitSphereProduct p) (u v : E) :
    sectionValue t (-r) (mirror p) (mirror u) (mirror v) = sectionValue t r p u v := by
  let H := chartMetric t r p
  let K := chartMetric t (-r) (mirror p)
  have hy := unitSphereProduct_mirror p hp
  have inv : (K 0).IsInvertible := (chartMetric_positive h hy).invertible
  have pull : ∀ z u v, K (mirror z) (mirror u) (mirror v) = H z u v :=
    chartMetric_mirror t r p hp
  have numerator := curvNum_linear_pullback mirror pull (chartMetric_smooth t r hp)
    (chartMetric_smooth t (-r) hy) mirror_involutive inv u v
  have pairing (a b : E) : K 0 (mirror a) (mirror b) = H 0 a b :=
    by simpa only [map_zero] using pull 0 a b
  change curvNum (K 0) (fderiv ℝ (fderiv ℝ K) 0) (gamma K 0) (mirror u) (mirror v) /
      areaSq (K 0) (mirror u) (mirror v) =
    curvNum (H 0) (fderiv ℝ (fderiv ℝ H) 0) (gamma H 0) u v / areaSq (H 0) u v
  simp only [numerator, areaSq, pairing]

theorem curve_smooth {t : ℝ} (ht : Admissible t 0) (x : Frame ℝ) :
    ContDiffAt ℝ ∞ (curve t x) 0 := by
  have ind : Independent (shear x.p 0 x.u) (shear x.p 0 x.v) := by
    rw [shear_zero_param, shear_zero_param]
    exact x.independent
  exact contDiffAt_const.mul
    (smooth_sectionValue contDiffAt_const contDiffAt_id contDiffAt_const
      (smooth_shear contDiffAt_const contDiffAt_id contDiffAt_const)
      (smooth_shear contDiffAt_const contDiffAt_id contDiffAt_const) ht x.hp ind)

theorem curve_equator_even {t r : ℝ} (h : Admissible t (-r))
    (p : E) (hp : unitSphereProduct p) (hs : zs p = 0) (ht : zt p = 0) :
    curve t (equatorFrame p hp hs ht) (-r) = curve t (equatorFrame p hp hs ht) r := by
  have fixed := (mirror_fixed_iff p).mpr ⟨hs, ht⟩
  have he := sectionValue_mirror h p hp (shear p r (Eu p)) (shear p r (Ev p))
  rw [← shear_mirror, ← shear_mirror, fixed, mirror_Eu, mirror_Ev] at he
  exact congrArg (fun a : ℝ ↦ 18 * a) he

private theorem even_derivative {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0)
    (he : ∀ᶠ s in 𝓝 (0 : ℝ), f (-s) = f s) : deriv f 0 = 0 := by
  have hn : HasDerivAt (fun s : ℝ ↦ -s) (-1) 0 := (hasDerivAt_id' 0).neg
  have h := hf.hasDerivAt.comp_of_eq 0 hn (by simp)
  have eq : (f ∘ fun s : ℝ ↦ -s) =ᶠ[𝓝 0] f := he
  have e := h.unique (hf.hasDerivAt.congr_of_eventuallyEq eq)
  linarith

theorem equator_firstCoeff {t d : ℝ} (hd : 0 < d)
    (ha : ∀ r, |r| < d → Admissible t r)
    (p : E) (hp : unitSphereProduct p) (hs : zs p = 0) (ht : zt p = 0) :
    firstCoeff t (equatorFrame p hp hs ht) = 0 := by
  have h₀ := ha 0 (by rwa [abs_zero])
  apply even_derivative ((curve_smooth h₀ _).differentiableAt (by simp))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with r hr
  apply curve_equator_even
  apply ha
  simpa [Metric.mem_ball] using hr

end Hopf.Ambient
