import Hopf.CoeffHalf
import Hopf.CoeffShape

/-!
# The two angular and the two normal directions
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

open Surface

variable {z : Anchor}

theorem along_tangent (z : Anchor) (i : Param) : tangentAt z.1 (along z i) :=
  angular_tangent z _ _

theorem across_tangent (hz : z ∈ anchors) (n : Param) :
    tangentAt z.1 (across z n) := by
  change dot z.1.1 (scale3 _ z.2) = 0 ∧ dot z.1.2 (scale3 _ z.2) = 0
  rw [dot_scale_right,dot_scale_right,dot_comm z.1.1,dot_comm z.1.2,hz.2.2.1,hz.2.2.2]
  simp

theorem half_orthogonal (hz : z ∈ anchors) (i n : Param) :
    half z.1 (along z i) (across z n) = 0 := by
  have e : across z n = (n.1+n.2) • (z.2, (0 : Vec)) +
      (n.1-n.2) • ((0 : Vec),z.2) := by simp [across,axial,Prod.smul_mk,Prod.mk_add_mk]
  obtain ⟨a,b⟩ := metric_torus_normal (by norm_num : (0:ℝ) ≤ 1)
    hz.2.2 (splitPair i).1 (splitPair i).2
  change 1/2 * metric 1 z.1 (torusVector _ _ _ _) (across z n) = 0
  rw [e,map_add,map_smul,map_smul,a,b]
  simp

theorem half_sym (p : E) : Symmetric (half p) := by
  intro u v
  exact congrArg ((1/2:ℝ) * ·) (metric_symm zero_le_one p u v)

private theorem expand_vector {m x u : Vec}
    (hm : dot m m = 1) (hx : dot x x = 1) (h : dot m x = 0) (ht : dot x u = 0) :
    u = scale3 (dot (cross m x) u) (cross m x) + dot m u • m := by
  have e : (dot m m * dot x x - (dot m x)^2) • u =
      scale3 (dot (cross m x) u) (cross m x) +
      (dot x x * dot m u - dot m x * dot x u) • m +
      (dot m m * dot x u - dot m x * dot m u) • x := by
    ext <;> dsimp [dot,cross,scale3] <;> ring
  simpa [hm,hx,h,ht] using e

theorem tangent_components (hz : z ∈ anchors) {w : E} (hw : tangentAt z.1 w) :
    ∃ i n : Param, w = along z i + across z n := by
  have h (a b : ℝ) : ∃ x, splitPair x = (a,b) := by
    refine ⟨((a+b)/2,(a-b)/2),?_⟩
    ext <;> dsimp [splitPair] <;> ring
  obtain ⟨i,hi⟩ := h (dot (cross z.2 z.1.1) w.1) (dot (cross z.2 z.1.2) w.2)
  obtain ⟨n,hn⟩ := h (dot z.2 w.1) (dot z.2 w.2)
  refine ⟨i,n,?_⟩
  change w = angularVector z (splitPair i) + axial z.2 (splitPair n).1 (splitPair n).2
  rw [hi,hn]
  exact Prod.ext (expand_vector hz.2.1 hz.1.1 hz.2.2.1 hw.1)
    (expand_vector hz.2.1 hz.1.2 hz.2.2.2 hw.2)

theorem axis_disjoint (z : Anchor) (i n : Param) :
    acceleration z.1 (along z i) (across z n) = 0 := by
  have h (x m : Vec) (a b : ℝ) : dot (scale3 a (cross m x)) (b • m) = 0 := by
    dsimp [dot,cross,scale3]
    ring
  simp only [acceleration,along,angularVector,torusVector,across,axial,h,neg_zero,
    zero_smul,Prod.mk_zero_zero]

end Hopf.Ambient.Reduction.Auxiliary
