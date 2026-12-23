import Hopf.LatitudeBelt
import Hopf.LatitudeInverse
import Hopf.LatitudeLongitude
import Hopf.LatitudePeriods
import Hopf.LatitudePull

/-!
# Extension of periodic tensors to the product of spheres
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface

open Normal (Space Tensor hor)

variable {B : Tensor} {p : E}

/-- Evaluate in latitude coordinates, recovering both angular and vertical rates. -/
def extend (B : Tensor) (p : E) : Form :=
  (((B (longitude p, lat p)).comp (recover p)).flip.comp (recover p)).flip

theorem extend_apply (B : Tensor) (p u v : E) :
    extend B p u v = B (longitude p, lat p) (recover p u) (recover p v) := rfl

theorem extend_sym (hs : ∀ y, Normal.sym (B y)) (p : E) : Symmetric (extend B p) :=
  fun u v ↦ hs _ (recover p u) (recover p v)

theorem pull_extend (hb : periodic B) {y : Space} (hy : inside y.2) :
    pull (extend B) y = B y := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [pull_apply, extend_apply, lat_chart hy, hb.eq_of_belt (longitude_chart hy),
    recover_chart hy, recover_chart hy]

theorem pull_extend_germ (hb : periodic B) (x : Param) :
    pull (extend B) =ᶠ[𝓝 (hor x)] B := by
  have h : ∀ᶠ y in 𝓝 (hor x), inside y.2 := (continuous_snd.tendsto (hor x)).eventually inside_near
  exact h.mono fun _ hy ↦ pull_extend hb hy

theorem smooth_extend_visible (hb : periodic B) (hB : ContDiff ℝ ∞ B)
    (hp : unitSphereProduct p) (hv : visible p) : ContDiffAt ℝ ∞ (extend B) p := by
  have a := hb.contDiffAt_of_belt hB (smooth_lat hp hv) (local_longitude hv)
  have b := smooth_recover hv
  apply smooth_operator
  apply smooth_operator
  exact (a.fst'.fst'.clm_apply (b.fst'.fst'.clm_apply contDiffAt_snd.fst')).clm_apply
    (b.fst'.fst'.clm_apply contDiffAt_snd)

variable {δ : ℝ}

def Supported (B : Tensor) (δ : ℝ) : Prop :=
  ∀ y z : Param, δ^2 ≤ z.1^2 + z.2^2 → B (y,z) = 0

theorem extend_zero (hz : Supported B δ) (hp : δ^2 ≤ latitudeSq p) : extend B p = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [extend_apply, hz _ _ hp]
  rfl

/-- At a pole the cutoff vanishes on a whole ambient neighborhood. -/
theorem smooth_extend (hb : periodic B) (hB : ContDiff ℝ ∞ B) (hd : 0 < δ)
    (hr : δ < Real.pi / 2) (hz : Supported B δ) (hp : unitSphereProduct p) :
    ContDiffAt ℝ ∞ (extend B) p := by
  by_cases hv : visible p
  · exact smooth_extend_visible hb hB hp hv
  · exact contDiffAt_const.congr_of_eventuallyEq
      ((outside_cap hd hr hp hv).mono fun _ h ↦ extend_zero hz h)

end Hopf.Ambient.Latitude
