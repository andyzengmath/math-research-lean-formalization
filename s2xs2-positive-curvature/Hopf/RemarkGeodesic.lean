import Hopf.RemarkValid
import Hopf.RemarkCircle
import Hopf.RemarkConnection
import Hopf.SurfaceGauss

/-!
# Zero acceleration in the two angular coordinates
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

open Surface

variable {g : Auxiliary.Field} {b t : ℝ} {z : Anchor}

/-- The induced metric is constant in the two affine angles. -/
def FlatEntries (H : E → Form) (z : Anchor) : Prop :=
  ∀ i j, Surface.entry (H ∘ torusChart z) (torusChart z) i j =ᶠ[𝓝 0] fun _ ↦ angularBase i j

def Geodesic (H : E → Form) (z : Anchor) : Prop :=
  FlatEntries H z ∧ ∀ i j, accel H (torusChart z) 0 i j = 0

theorem geodesic_of_reflection (h : Regular g) (hz : z ∈ anchors)
    (hp : Positive (chartOf g t z.1 0))
    (href : ∀ y u v, chartOf g t z.1 (reflect z.2 y) (reflect z.2 u) (reflect z.2 v) =
      chartOf g t z.1 y u v)
    (he : ∀ (p : E), (p,z.2) ∈ anchors → ∀ i j,
      g t p (angularVector (p,z.2) i) (angularVector (p,z.2) j) = angularBase i j) :
    Geodesic (chartOf g t z.1) z := by
  have hi : FlatEntries (chartOf g t z.1) z := by
    intro i j
    filter_upwards [torusChart_entry g hz i j] with y hy
    exact (hy t).trans (he _ (circle_mem hz y) i j)
  have ha := angular_gamma_zero hz (h.chart_smooth t _ hz.1) hp href
    (torusChart_smooth hz) (torusChart_zero hz) (d_torusChart hz) (dd_torusChart hz) hi
  refine ⟨hi,fun i j ↦ ?_⟩
  rw [accel,dd_torusChart hz,d_torusChart hz,d_torusChart hz,torusChart_zero hz,ha,zero_add]

theorem Regular.initial_geodesic (h : Regular g) (hz : z ∈ anchors) :
    Geodesic (chartOf g 0 z.1) z := by
  apply geodesic_of_reflection h hz
  · rw [chartOf_zero h.zero]
    exact fun u hu ↦ mul_pos (by norm_num : (0:ℝ) < 1/2) (centered_pos zero_le_one _ _ hu)
  · intro y u v
    rw [chartOf_zero h.zero]
    exact congrArg ((1/2:ℝ) * ·) (centered_reflect_fixed zero_le_one hz.2.1 hz.2.2 y u v)
  · intro p hp i j
    rw [h.zero]
    exact half_angular hp i j

structure TorusPath (g : Auxiliary.Field) : Prop where
  regular : Regular g
  invariant : ∀ t p u v, g t (mirror p) (mirror u) (mirror v) = g t p u v
  rate : ∀ {z : Anchor}, z ∈ anchors → ∀ i j,
    HasDerivAt (fun s ↦ g s z.1 (angularVector z i) (angularVector z j)) 0 0
  fixed : ∀ {z : Anchor}, z ∈ anchors → tiltSq z = 0 → ∀ t i j,
    g t z.1 (angularVector z i) (angularVector z j) = angularBase i j

theorem wulle_path : TorusPath wulle :=
  ⟨wulle_regular,wulle_mirror,wulle_angular_zero_rate,wulle_angular_zero_tilt⟩

theorem direct_path : TorusPath direct :=
  ⟨direct_regular,direct_mirror,direct_angular_zero_rate,direct_angular_zero_tilt⟩

theorem TorusPath.equator (h : TorusPath g) (hv : Valid g b) (ht : |t| < b)
    (hz : z ∈ anchors) (hm : z.2 = eC) : Geodesic (chartOf g t z.1) z := by
  have hR : mirror = reflect z.2 := by rw [hm,mirror_eq_reflect]
  apply geodesic_of_reflection h.regular hz (hv t ht _ hz.1)
  · intro y u v
    have hx := chartOf_mirror (h.invariant t) z.1 y u v
    rwa [hR,(reflect_fixed_iff hz.2.1 _).mpr hz.2.2] at hx
  · intro p hp i j
    apply h.fixed hp
    simp [tiltSq,hm,dot,eA,eB,eC]

end Hopf.Ambient.Reduction.Auxiliary
