import Hopf.SlopeLift
import Hopf.SlopeCross

/-!
# Angular and normal horizontal data at a torus

The two normal components of the lift are obtained by adding and subtracting
the axial sum and difference modes of the graph.
-/

noncomputable section
namespace Hopf.Ambient.Deformation
open Cheeger

def normalX (C r s : ℝ) : ℝ := (r-s)/(3-C) + (r+s)/(3+C)

def normalY (C r s : ℝ) : ℝ := (r+s)/(3+C) - (r-s)/(3-C)

def normalSpin (z : Anchor) (R T : ℝ) : Vec :=
  (-1/2 : ℝ) • (R • cross z.2 z.1.1 + T • cross z.2 z.1.2)

private theorem down_sub (p u v : E) : down p (u-v) = down p u - down p v := by
  have a : orbitAdj p (u-v) = orbitAdj p u - orbitAdj p v := by
    ext <;> simp [orbitAdj, add3, cross] <;> ring
  have b (x y : Vec) : orbit p (x-y) = orbit p x - orbit p y := by
    ext <;> simp [orbit, cross] <;> ring
  rw [down, a, smul_sub, b, down, down]
  abel

private theorem lift_sub {p : E} (hp : unitSphereProduct p) (u v : E) :
    (lift p (u-v)).1 = (lift p u).1 - (lift p v).1 := by
  have e := lift_down hp ((lift p u).1 - (lift p v).1)
  rw [down_sub, down_lift hp, down_lift hp] at e
  exact e

theorem normal_lift {z : Anchor} (hz : z ∈ anchors) (r s : ℝ) :
    let C := dot z.1.1 z.1.2
    let R := normalX C r s
    let T := normalY C r s
    let W := lift z.1 (axial z.2 r s)
    W.1 = axial z.2 R T ∧ W.2 = normalSpin z R T := by
  let C := dot z.1.1 z.1.2
  let W := lift z.1 (axial z.2 r s)
  have one : W.1 = axial z.2 (normalX C r s) (normalY C r s) := by
    let a := (r-s)/2
    let g := (r+s)/2
    have h := lift_sub hz.1 (Slope.dColumn z a g) (Slope.dColumn z 0 0)
    rw [(Slope.horizontal hz a 0 g 0).1, (Slope.horizontal hz 0 0 0 0).1] at h
    have diff (u v : ℝ) : Slope.dColumn z u v - Slope.dColumn z 0 0 =
        axial z.2 (u+v) (v-u) := by simp [Slope.dColumn, axial]
    simp only [Slope.liftScale, mul_zero, zero_div, diff, sub_neg_eq_add,
      show a+g = r by unfold a g; ring, show g-a = s by unfold a g; ring] at h
    change (lift z.1 (axial z.2 r s)).1 = _
    rw [h]
    unfold normalX normalY C a g
    congr 1 <;> ring
  have rot : orbitAdj z.1 W.1 = (2 : ℝ) • W.2 := lift_moment hz.1 _
  rw [one] at rot
  refine ⟨one, (show W.2 = (1/2 : ℝ) • orbitAdj z.1
      (axial z.2 (normalX C r s) (normalY C r s)) by
      rw [rot, smul_smul, show (1/2 : ℝ)*2 = 1 by norm_num, one_smul]).trans ?_⟩
  dsimp only [C]
  ext <;> simp [normalSpin, axial, orbitAdj, add3, cross] <;> ring

private theorem turn_back {m x : Vec} (hu : dot x x = 1) (hp : dot m x = 0) (a : ℝ) :
    cross x (scale3 a (cross m x)) = a • m := by
  have e : cross x (scale3 a (cross m x)) = a • (dot x x • m - dot m x • x) := by
    ext <;> simp [cross, scale3, dot] <;> ring
  simp [e, hu, hp]

theorem angular_spin {z : Anchor} (hz : z ∈ anchors) (u v : ℝ) :
    (lift z.1 (torusVector z.1 z.2 u v)).2 = ((u+v)/4) • z.2 := by
  have h : orbitAdj z.1 (torusVector z.1 z.2 u v) = scale3 (u+v) z.2 := by
    simp only [orbitAdj, torusVector, turn_back hz.1.1 hz.2.2.1, turn_back hz.1.2 hz.2.2.2]
    ext <;> simp [add3, scale3] <;> ring
  change solve3 z.1 (orbitAdj z.1 (torusVector z.1 z.2 u v)) = _
  rw [h]
  simp only [solve3, dot_scale_right, dot_comm z.1.1 z.2, dot_comm z.1.2 z.2, hz.2.2.1,
    hz.2.2.2, mul_zero, add_zero, zero_div]
  ext <;> simp [scale3, add3] <;> ring

theorem normal_tangent {z : Anchor} (hz : z ∈ anchors) (r s : ℝ) :
    tangentAt z.1 (axial z.2 r s) := by
  change dot z.1.1 (scale3 r z.2) = 0 ∧ dot z.1.2 (scale3 s z.2) = 0
  simp only [dot_scale_right, dot_comm z.1.1 z.2, dot_comm z.1.2 z.2, hz.2.2.1, hz.2.2.2,
    mul_zero, and_self]

theorem angular_tangent (z : Anchor) (u v : ℝ) :
    tangentAt z.1 (torusVector z.1 z.2 u v) := by
  have h := orbit_tangent z.1 z.2
  simp only [torusVector, tangentAt, dot_scale_right, show dot z.1.1 (cross z.2 z.1.1) = 0
    from h.1, show dot z.1.2 (cross z.2 z.1.2) = 0 from h.2, mul_zero, and_self]

end Hopf.Ambient.Deformation
