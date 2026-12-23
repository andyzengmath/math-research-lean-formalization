import Hopf.SlopeFrame
import Hopf.SlopeLift

/-!
# The exact squared area of the four-slope frame

Reading the first component of the lift recovers the metric pairing on
each pair of graph vectors, with no differentiation.
-/

noncomputable section
namespace Hopf.Ambient.Slope
open Cheeger Deformation

def gram (C α β γ δ : ℝ) : ℝ :=
  (3 + 6/(3-C)*α^2 + 6/(3+C)*γ^2) * (3/2 + 6/(3+C)*β^2 + 6/(3-C)*δ^2) -
    (6/(3-C)*α*δ + 6/(3+C)*γ*β)^2

private theorem sphere_pair {m x : Vec} (hm : dot m m = 1) (hx : dot x x = 1)
    (ha : dot m x = 0) (u v a b : ℝ) :
    dot (u • cross m x + a • m) (v • cross m x + b • m) = u*v + a*b := by
  have h : dot (u • cross m x + a • m) (v • cross m x + b • m) =
      u*v*(dot m m * dot x x - (dot m x)^2) + a*b*dot m m := by
    simp [dot, cross]
    ring
  simp [h, hm, hx, ha]

private theorem split_pair {z : Anchor} (hz : z ∈ anchors) (u v a b r s c d : ℝ) :
    dot6 (torusVector z.1 z.2 u v + axial z.2 a b)
      (torusVector z.1 z.2 r s + axial z.2 c d) = u*r + a*c + (v*s + b*d) :=
  congrArg₂ (· + ·) (sphere_pair hz.2.1 hz.1.1 hz.2.2.1 u r a c)
    (sphere_pair hz.2.1 hz.1.2 hz.2.2.2 v s b d)

private theorem star_via_lift (p u v : E) : star p u v = 3/2 * dot6 (lift p u).1 v := by
  rw [star, starOp, dot6_comm, dot6_scale_right, dot6_comm]
  rfl

attribute [local irreducible] chartMetric lift

theorem graph_gram {z : Anchor} (hz : z ∈ anchors) (α β γ δ : ℝ) :
    areaSq (chartMetric 0 0 z.1 0) (dColumn z α γ) (eColumn z β δ) =
      gram (dot z.1.1 z.1.2) α β γ δ := by
  let x := graph z hz α β γ δ
  have hu : tangentAt z.1 (dColumn z α γ) := x.hu
  have hv : tangentAt z.1 (eColumn z β δ) := x.hv
  obtain ⟨hd, he⟩ := horizontal hz α β γ δ
  rw [areaSq, chartMetric_at_center 0 0 hu hu, chartMetric_at_center 0 0 hv hv,
    chartMetric_at_center 0 0 hu hv, g_origin, g_origin, g_origin, star_via_lift,
    star_via_lift, star_via_lift, hd, he]
  simp only [dColumn, eColumn, horizE, split_pair hz, gram, liftScale, sub_neg_eq_add]
  ring

theorem gram_zero (C : ℝ) : gram C 0 0 0 0 = 9/2 := by
  norm_num [gram]

theorem gram_pos {z : Anchor} (hz : z ∈ anchors) (α β γ δ : ℝ) :
    0 < gram (dot z.1.1 z.1.2) α β γ δ := by
  rw [← graph_gram hz]
  exact frame_area_pos admissible_zero (graph z hz α β γ δ)

end Hopf.Ambient.Slope
