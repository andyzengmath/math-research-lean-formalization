import Hopf.MixedCoefficient
import Hopf.AreaScreen

/-!
# The quadratic time response as a function of four graph coordinates

Use the angular basis for the response. This gives a function on the ambient
product space, so the slope differential is an ordinary Fréchet derivative.
-/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Deformation
open Cheeger Slope

def graphPlane (z : Anchor) (hz : z ∈ anchors) (w : Four) : Frame ℝ :=
  graph z hz w.1 w.2.1 w.2.2.1 w.2.2.2

def graphQ (z : Anchor) (w : Four) : ℝ :=
  quadratic (dot z.1.1 z.1.2) w.1 w.2.1 w.2.2.1 w.2.2.2

def graphL (z : Anchor) (w : Four) : ℝ :=
  mixed (dot z.1.1 z.1.2) (dot z.2 (cross z.1.1 z.1.2)) (dot eA z.2) (dot eB z.2)
    w.1 w.2.1 w.2.2.1 w.2.2.2

theorem graphQ_smul (z : Anchor) (w : Four) (s : ℝ) :
    graphQ z (s • w) = s^2 * graphQ z w := by
  exact quadratic_scale _ _ _ _ _ _

theorem graphL_smul (z : Anchor) (w : Four) (s : ℝ) :
    graphL z (s • w) = s * graphL z w := by
  simp only [graphL, mixed, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

def graphResponse (t : ℝ) (z : Anchor) (w : Four) : ℝ :=
  response t z.1 (U z + stepU z.2 w.1 w.2.1 w.2.2.1 w.2.2.2)
    (V z + stepV z.2 w.1 w.2.1 w.2.2.1 w.2.2.2)

def slopeCovector (t : ℝ) (z : Anchor) (w : Four) : Four →L[ℝ] ℝ :=
  fderiv ℝ (graphResponse t z) w

attribute [local irreducible] response sec

theorem graphResponse_smul {z : Anchor} (hz : z ∈ anchors) (t : ℝ) (w : Four) (s : ℝ) :
    let x := angleGraph z hz w.1 w.2.1 w.2.2.1 w.2.2.2 s
    graphResponse t z (s • w) = response t x.p x.u x.v := by
  have a : stepU z.2 (s*w.1) (s*w.2.1) (s*w.2.2.1) (s*w.2.2.2) =
      s • stepU z.2 w.1 w.2.1 w.2.2.1 w.2.2.2 := by
    ext <;> simp [stepU, axial] <;> ring
  have b : stepV z.2 (s*w.1) (s*w.2.1) (s*w.2.2.1) (s*w.2.2.2) =
      s • stepV z.2 w.1 w.2.1 w.2.2.1 w.2.2.2 := by
    ext <;> simp [stepV, axial] <;> ring
  simp only [graphResponse, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, a, b, angleGraph, U, V]

theorem graph_time {z : Anchor} (hz : z ∈ anchors) {t : ℝ} (ht : Admissible t 0) (w : Four) :
    18 * sec t 0 (graphPlane z hz w) =
      18 * sec 0 0 (graphPlane z hz w) + t^2 * graphResponse t z w := by
  have e (v : ℝ) : sec v 0 (graphPlane z hz w) =
      sec v 0 (angleGraph z hz w.1 w.2.1 w.2.2.1 w.2.2.2 1) := by
    simpa only [graphPlane, one_mul] using angleGraph_sec hz w.1 w.2.1 w.2.2.1 w.2.2.2 1 v 0
  have a := graphResponse_smul hz t w 1
  rw [one_smul] at a
  rw [e t, e 0, a]
  exact section_time ht _

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {t : X → ℝ} {z : X → Anchor} {w : X → Four}

theorem smooth_graphResponse (ht : ContDiffAt ℝ ∞ t x) (hz : ContDiffAt ℝ ∞ z x)
    (hw : ContDiffAt ℝ ∞ w x) (ha : Admissible (t x) 0) (hm : z x ∈ anchors) :
    ContDiffAt ℝ ∞ (fun y ↦ graphResponse (t y) (z y) (w y)) x := by
  have hs (f : Vec → ℝ → ℝ → ℝ → ℝ → E)
      (hf : ∀ p : Vec × Four, ContDiffAt ℝ ∞
        (fun q : Vec × Four ↦ f q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) p) :
      ContDiffAt ℝ ∞ (fun y ↦ f (z y).2 (w y).1 (w y).2.1 (w y).2.2.1 (w y).2.2.2) x :=
    (hf _).comp x (hz.snd.prodMk hw)
  have hu := ((smooth_U _).comp x hz).add (hs stepU (by intro p; unfold stepU axial; fun_prop))
  have hv := ((smooth_V _).comp x hz).add (hs stepV (by intro p; unfold stepV axial; fun_prop))
  apply smooth_response ht hz.fst hu hv hm.1 _ ha
  have h := (angleGraph (z x) hm (w x).1 (w x).2.1 (w x).2.2.1 (w x).2.2.2 1).independent
  simpa only [angleGraph, one_smul, U, V, Function.comp_apply] using h

theorem smooth_slopeCovector (ht : ContDiffAt ℝ ∞ t x) (hz : ContDiffAt ℝ ∞ z x)
    (hw : ContDiffAt ℝ ∞ w x) (ha : Admissible (t x) 0) (hm : z x ∈ anchors) :
    ContDiffAt ℝ ∞ (fun y ↦ slopeCovector (t y) (z y) (w y)) x := by
  let f := fun y ↦ graphResponse (t y) (z y)
  have h : ContDiffAt ℝ ∞ (Function.uncurry f) (x, w x) :=
    smooth_graphResponse ht.fst' hz.fst' contDiffAt_snd ha hm
  exact h.fderiv hw (by simp)

end

theorem slope_line {z : Anchor} (hz : z ∈ anchors) {t : ℝ} (ht : Admissible t 0)
    (b : Four) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ graphResponse t z (r • b)) (slopeCovector t z (s • b) b) s := by
  have h : ContDiffAt ℝ ∞ (graphResponse t z) (s • b) :=
    smooth_graphResponse contDiffAt_const contDiffAt_const contDiffAt_id ht hz
  have line : HasDerivAt (fun r : ℝ ↦ r • b) b s := by
    simpa using (hasDerivAt_id' s).smul_const b
  exact (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s line

theorem slopeCovector_zero {z : Anchor} (hz : z ∈ anchors) (w : Four) :
    slopeCovector 0 z 0 w = 4 * graphL z w := by
  have a := slope_line hz admissible_zero w 0
  rw [zero_smul] at a
  simp_rw [graphResponse_smul hz] at a
  exact a.unique (slope_response hz (angleGraph_curve hz _ _ _ _) (angleGraph_zero hz _ _ _ _)
    (timeNumerator_deriv hz _ _ _ _))

end Hopf.Ambient.Deformation
