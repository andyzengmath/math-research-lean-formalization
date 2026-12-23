import Hopf.NormalLift
import Hopf.ConnectionProjection

/-!
# The normal connection on the two angular directions

Only the two normal components of the background connection enter the
variation of the curvature of a graph.
-/

noncomputable section
namespace Hopf.Ambient.Deformation
open Cheeger

private theorem normal_component {m x : Vec} (hm : dot m m = 1) (hx : dot m x = 0)
    (b : Vec) (k h R : ℝ) :
    -dot m (cross b (k • cross m x) + cross (h • m) (R • m) +
      cross ((1/2 : ℝ) • cross (h • m) b) x) = (h/2-k)*dot b x := by
  have e : -dot m (cross b (k • cross m x) + cross (h • m) (R • m) +
      cross ((1/2 : ℝ) • cross (h • m) b) x) =
      (h/2-k) * (dot m m * dot b x - dot m x * dot b m) := by
    simp [dot, cross]
    ring
  rw [e, hm, hx, one_mul, zero_mul, sub_zero]

private theorem spin_pair (z : Anchor) (R T : ℝ) :
    let S := dot z.2 (cross z.1.1 z.1.2)
    dot (normalSpin z R T) z.1.1 = T*S/2 ∧
      dot (normalSpin z R T) z.1.2 = -R*S/2 := by
  constructor <;> simp [normalSpin, dot, cross] <;> ring

private theorem normal_rows {z : Anchor} (hz : z ∈ anchors) (u v r s : ℝ) :
    let C := dot z.1.1 z.1.2
    let S := dot z.2 (cross z.1.1 z.1.2)
    let W := gamma (chartMetric 0 0 z.1) 0 (torusVector z.1 z.2 u v) (axial z.2 r s)
    dot z.2 W.1 = (v-7*u)*S*normalY C r s/16 ∧
      dot z.2 W.2 = (7*v-u)*S*normalX C r s/16 := by
  let C := dot z.1.1 z.1.2
  let m := z.2
  let Z := torusVector z.1 m u v
  let N := axial m r s
  let W := gamma (chartMetric 0 0 z.1) 0 Z N
  let R := normalX C r s
  let T := normalY C r s
  let b := normalSpin z R T
  let h := (u+v)/4
  let F := orbit Z b + orbit (axial m R T) (h • m) +
    orbit z.1 ((1/2 : ℝ) • cross (h • m) b)
  have e {n : E} (hn : tangentAt z.1 n) : dot6 W n = -dot6 F n := by
    have g := connection_projection hz.1 (angular_tangent z u v) (normal_tangent hz r s) hn
    obtain ⟨a, k⟩ := normal_lift hz r s
    dsimp only at g
    rw [a, k, angular_spin hz] at g
    exact g
  have fst : tangentAt z.1 (m, (0 : Vec)) := by
    exact ⟨(dot_comm _ _).trans hz.2.2.1, by simp [dot]⟩
  have snd : tangentAt z.1 ((0 : Vec), m) := by
    exact ⟨by simp [dot], (dot_comm _ _).trans hz.2.2.2⟩
  have a := e fst
  have d := e snd
  have dz (x : Vec) : dot x 0 = 0 := by simp [dot]
  simp only [dot6, dz, add_zero, zero_add, dot_comm W.1 m, dot_comm W.2 m,
    dot_comm F.1 m, dot_comm F.2 m] at a d
  have f : -dot m F.1 = (h/2-u)*dot b z.1.1 :=
    normal_component hz.2.1 hz.2.2.1 b u h R
  have g : -dot m F.2 = (h/2-v)*dot b z.1.2 :=
    normal_component hz.2.1 hz.2.2.2 b v h T
  obtain ⟨x, y⟩ := spin_pair z R T
  change dot b z.1.1 = _ at x
  change dot b z.1.2 = _ at y
  rw [f, x] at a
  rw [g, y] at d
  exact ⟨a.trans (by dsimp only [h, T, C]; ring), d.trans (by dsimp only [h, R, C]; ring)⟩

theorem normal_connection {z : Anchor} (hz : z ∈ anchors) (r s : ℝ) :
    let C := dot z.1.1 z.1.2
    let S := dot z.2 (cross z.1.1 z.1.2)
    let R := gamma (chartMetric 0 0 z.1) 0
    let w := axial z.2 r s
    let u := torusU z.1 z.2
    let v := torusV z.1 z.2
    dot z.2 (R u w).1 = -7*S*normalY C r s/16 ∧
      dot z.2 (R u w).2 = -S*normalX C r s/16 ∧
      dot z.2 (R v w).1 = S*normalY C r s/16 ∧
      dot z.2 (R v w).2 = 7*S*normalX C r s/16 := by
  have a := normal_rows hz 1 0 r s
  have b := normal_rows hz 0 1 r s
  have hu : torusVector z.1 z.2 1 0 = torusU z.1 z.2 := by
    ext <;> simp [torusVector, torusU, scale3, zero3]
  have hv : torusVector z.1 z.2 0 1 = torusV z.1 z.2 := by
    ext <;> simp [torusVector, torusV, scale3, zero3]
  norm_num [hu, hv] at a b ⊢
  exact ⟨a.1, a.2, b⟩

end Hopf.Ambient.Deformation
