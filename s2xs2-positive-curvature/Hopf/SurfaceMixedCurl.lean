import Hopf.SurfaceMovingEntry
import Hopf.SurfacePerturb

/-!
# Angular curl of the mixed variation
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Surface

attribute [local irreducible] gForm baseForm perturb lieForm lowerL

def normalField (w : Param → Param) (y : Param) : E := vert (w y)

def normalShape (t : ℝ) (w : Param → Param) (i j y : Param) : ℝ :=
  loweredShape (lieForm t) (normalField w y) i j y

def normalFlux (t : ℝ) (w : Param → Param) :=
  flux2 (normalShape t w eU eV) (normalShape t w eV eV)

def correctionCurl (w : Param → Param) : Param → ℝ :=
  angularCurl (shapeX angleW w) (shapeY angleW w) (shapeZ angleW w)

variable {w : Param → Param} {x : Param}

theorem normalShape_smooth (t : ℝ) (hw : ContDiffAt ℝ ∞ w x) (i j : Param) :
    ContDiffAt ℝ ∞ (normalShape t w i j) x :=
  smooth_loweredShape (smooth_lie_at t (belt x)) (smooth_vert hw) i j

private theorem three_curls {F : Param → Param → Param → ℝ} {U V W : Param → ℝ}
    (hu : ∀ y, F eU eU y = U y) (hv : ∀ y, F eU eV y = V y) (hw : ∀ y, F eV eV y = W y) :
    curl eU eV F x = angularCurl U V W x := by
  rw [curl_eq_angularCurl, funext hu, funext hv, funext hw]

/-- Cancellation of the two lowered derivatives of the rotation field. -/
theorem mixed_curl (t : ℝ) (x : Param) (hw : ContDiff ℝ ∞ w) :
    curl eU eV (entryRate t (moving x w) eU eV) x =
      -2 * t^2 * correctionCurl w x + 4 * normalFlux t w x := by
  have h : ContDiffAt ℝ ∞ w x := hw.contDiffAt
  have hn : ContDiffAt ℝ ∞ (normalField w) x := smooth_vert h
  have hr := smooth_crossEntry (smooth_lie_at t (belt x)) hn
  have hs := normalShape_smooth t h
  refine Eq.trans ?_ (angularCurl_first t (hr eU) (hr eV) (smooth_innerL t hn)
    (hs eU eU) (hs eU eV) (hs eV eV) (smooth_shapeX_W h) (smooth_shapeY_W h)
    (smooth_shapeZ_W h))
  apply three_curls
  · intro y
    rw [mixed_entry t x hw, perturb_uu]
    unfold normalShape normalField
    simp only [show eU.1 = 1 from rfl]
    ring
  · intro y
    rw [mixed_entry t x hw, perturb_uv]
    unfold normalShape normalField
    simp only [show eU.1 = 1 from rfl, show eV.1 = 0 from rfl]
    ring
  · intro y
    rw [mixed_entry t x hw, perturb_vv]
    unfold normalShape normalField
    simp only [show eV.1 = 0 from rfl]
    ring

end Hopf.Ambient.Surface
