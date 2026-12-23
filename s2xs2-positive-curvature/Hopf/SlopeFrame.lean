import Hopf.SlopeCoordinates
import Hopf.FrameCurve

/-!
# Frames along a ray in the four graph coordinates

The angular coefficient in each sphere factor is unchanged by the axial part of either column.
-/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Slope
open Cheeger Deformation

private theorem component_tangent {m x : Vec} (h : dot m x = 0) (a b : ℝ) :
    dot x (a • cross m x + b • m) = 0 := by
  have ht : dot x (cross m x) = 0 := by simp only [dot, cross]; ring
  change dot x (add3 (scale3 a _) (scale3 b _)) = 0
  rw [dot_add_right, dot_scale_right, dot_scale_right, ht, dot_comm x m, h]
  ring

private theorem angular_component {m x : Vec} (hm : dot m m = 1) (hx : dot x x = 1)
    (h : dot m x = 0) (a b : ℝ) : dot (cross m x) (a • cross m x + b • m) = a := by
  have ht : dot (cross m x) m = 0 := by simp only [dot, cross]; ring
  have hu : dot (cross m x) (cross m x) = dot m m * dot x x - (dot m x)^2 := by
    simp only [dot, cross]
    ring
  change dot _ (add3 (scale3 a _) (scale3 b _)) = a
  rw [dot_add_right, dot_scale_right, dot_scale_right, hu, hm, hx, h, ht]
  ring

/-- The angular difference and sum with their four prescribed normal slopes. -/
def graph (z : Anchor) (hz : z ∈ anchors) (α β γ δ : ℝ) : Frame ℝ where
  p := z.1
  u := dColumn z α γ
  v := eColumn z β δ
  hp := hz.1
  hu := ⟨component_tangent hz.2.2.1 _ _, component_tangent hz.2.2.2 _ _⟩
  hv := ⟨component_tangent hz.2.2.1 _ _, component_tangent hz.2.2.2 _ _⟩
  independent := by
    intro a b hab
    have lin {x u v : Vec} (eqn : add3 (scale3 a u) (scale3 b v) = zero3) :
        a * dot x u + b * dot x v = 0 := by
      have e := congrArg (dot x) eqn
      rw [dot_add_right, dot_scale_right, dot_scale_right] at e
      simpa [dot, zero3] using e
    have hx := lin (x := cross z.2 z.1.1) (congrArg Prod.fst hab)
    have hy := lin (x := cross z.2 z.1.2) (congrArg Prod.snd hab)
    have first := angular_component hz.2.1 hz.1.1 hz.2.2.1
    have second := angular_component hz.2.1 hz.1.2 hz.2.2.2
    rw [show dot _ (dColumn z α γ).1 = -1 from first _ _,
      show dot _ (eColumn z β δ).1 = 1 from first _ _] at hx
    rw [show dot _ (dColumn z α γ).2 = 1 from second _ _,
      show dot _ (eColumn z β δ).2 = 1 from second _ _] at hy
    constructor <;> linarith only [hx, hy]

/-- At fixed anchor, scaling all four slopes gives a smooth frame curve at zero. -/
theorem graph_curve {z : Anchor} (hz : z ∈ anchors) (α β γ δ : ℝ) :
    FrameCurve (fun s : ℝ ↦ graph z hz (s*α) (s*β) (s*γ) (s*δ)) := by
  refine ⟨contDiffAt_const, ?_, ?_⟩ <;>
    dsimp only [graph, dColumn, eColumn, axial] <;> fun_prop

end Hopf.Ambient.Slope
