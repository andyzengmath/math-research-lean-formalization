import Hopf.CoeffBackAreas

/-! The vertical pairing and its inverse at a unit equatorial anchor. -/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Reduction.Auxiliary
open Cheeger Deformation Slope
open Cheeger.Parametric

namespace CoeffBack

private theorem dot_parts (z : Anchor) (a b r : ℝ) (w : Vec) :
    dot (parts z a b r) w =
      a*(dot z.1.1 w - dot z.1.2 w) + b*(dot z.1.1 w + dot z.1.2 w) + r*dot z.2 w := by
  dsimp [dot, parts]
  ring

private theorem parts_pair {z : Anchor} (hz : z ∈ anchors) (a b r d e f : ℝ) :
    let c := dot z.1.1 z.1.2
    dot (parts z a b r) (parts z d e f) = 2*(1-c)*a*d + 2*(1+c)*b*e + r*f := by
  obtain ⟨⟨hx,hy⟩, hm, hmx, hmy⟩ := hz
  dsimp only
  rw [dot_parts z a b r, dot_comm z.1.1 (parts ..),
    dot_comm z.1.2 (parts ..), dot_comm z.2 (parts ..)]
  simp only [dot_parts, dot_comm z.1.2 z.1.1, dot_comm z.1.1 z.2, dot_comm z.1.2 z.2,
    hx, hy, hm, hmx, hmy]
  ring

private theorem vertical_form {p : E} (hp : unitSphereProduct p) (u v : Vec) :
    upstairs 1 (vertical p u) (vertical p v) =
      3 * dot u v - dot u p.1 * dot p.1 v - dot u p.2 * dot p.2 v := by
  have wedge (x : Vec) : dot (cross u x) (cross v x) =
      dot u v * dot x x - dot u x * dot x v := by
    dsimp [dot, cross]
    ring
  have neg (a b : Vec) : dot (-a) (-b) = dot a b := by simp [dot]
  simp only [upstairs, vertical, dot6, orbit, Prod.fst_neg, Prod.snd_neg, neg, wedge,
    hp.1, hp.2, inv_one, one_mul, mul_one]
  ring

private theorem inertia {z : Anchor} (hz : z ∈ anchors) (a b r : ℝ) (w : Vec) :
    let c := dot z.1.1 z.1.2
    upstairs 1 (vertical z.1 (parts z a b r)) (vertical z.1 w) =
      dot (parts z ((2+c)*a) ((2-c)*b) (3*r)) w := by
  rw [vertical_form hz.1]
  simp only [dot_parts, dot_comm z.1.2 z.1.1, hz.1.1, hz.1.2, hz.2.2.1, hz.2.2.2]
  ring

private theorem stretched_defect (x : Frame ℝ) :
    let X := Parametric.horizontal 1 x.p x.u
    let Y := Parametric.horizontal 1 x.p x.v
    defect (stretch 1 X) (stretch 1 Y) = (2:ℝ) • (area₁ x + area₂ x) + area₃ x := by
  let X := Parametric.horizontal 1 x.p x.u
  let Y := Parametric.horizontal 1 x.p x.v
  change cross (radius 1 • X.1.1) (radius 1 • Y.1.1) +
    cross (radius 1 • X.1.2) (radius 1 • Y.1.2) + _ = _
  rw [cross_homogeneous, cross_homogeneous, radius_sq (by norm_num : 0 ≤ (1:ℝ))]
  simp only [mul_one, smul_add, area₁, area₂, area₃]
  rfl

theorem correction_parts {z : Anchor} (hz : z ∈ anchors) (x : Frame ℝ) (hp : x.p = z.1)
    (a b r : ℝ) (he : (2:ℝ) • (area₁ x + area₂ x) + area₃ x = parts z a b r) :
    let c := dot z.1.1 z.1.2
    Parametric.correction 1 x = 2*(1-c)*a^2/(2+c) + 2*(1+c)*b^2/(2-c) + r^2/3 := by
  let c := dot z.1.1 z.1.2
  let w := parts z (a/(2+c)) (b/(2-c)) (r/3)
  let R := rotation 1 x
  let L := fun u v ↦ upstairs 1 (vertical z.1 u) (vertical z.1 v)
  have pair (v : Vec) : L R v = dot (parts z a b r) v := by
    have h := vertical_pairing (by norm_num : 0 < (1:ℝ)) x v
    rw [stretched_defect, he, hp] at h
    change 2*1*L R v = 2 * _ at h
    linarith only [h]
  obtain ⟨lo,hi⟩ := bounds hz
  have hl : 2+c ≠ 0 := by dsimp [c]; linarith
  have hr : 2-c ≠ 0 := by dsimp [c]; linarith
  have solve (v : Vec) : L w v = dot (parts z a b r) v := by
    dsimp only [L, w]
    rw [inertia hz]
    change dot (parts z ((2+c)*(a/(2+c))) ((2-c)*(b/(2-c))) (3*(r/3))) v = _
    field_simp [hl, hr]
  have symm : L w R = L R w := by
    dsimp only [L]
    rw [vertical_form hz.1, vertical_form hz.1, dot_comm w R, dot_comm w z.1.1,
      dot_comm w z.1.2, dot_comm z.1.1 R, dot_comm z.1.2 R]
    ring
  unfold Parametric.correction
  rw [hp]
  change L R R = _
  rw [pair, ← solve R, symm, pair]
  dsimp only [w]
  rw [parts_pair hz]
  change 2*(1-c)*a*(a/(2+c)) + 2*(1+c)*b*(b/(2-c)) + r*(r/3) = _
  change _ = 2*(1-c)*a^2/(2+c) + 2*(1+c)*b^2/(2-c) + r^2/3
  ring

theorem channel_energy {z : Anchor} (hz : z ∈ anchors) {x : Frame ℝ} (hp : x.p = z.1)
    (h k A G r : ℝ) (h₁ : area₁ x = (-h-k) • z.1.1) (h₂ : area₂ x = (h-k) • z.1.2)
    (h₃ : area₃ x = parts z (-2*A/3) (-2*G/3) r) :
    let c := dot z.1.1 z.1.2
    let ch := fun (q s a : ℝ) ↦ 2*s^2 + 2/9*(1-q)*a^2 + 6*(1-q)/(2+q)*(s+a/3)^2
    curvatureNum 1 x.p x.u x.v = ch c h A + ch (-c) k G + r^2/2 := by
  have defect_eq : (2:ℝ) • (area₁ x + area₂ x) + area₃ x =
      parts z (-2*h-2*A/3) (-2*k-2*G/3) r := by
    rw [h₁, h₂, h₃]
    ext <;> dsimp [parts] <;> ring
  have sphere (u : Vec) (s : ℝ) (hu : dot u u = 1) : dot (s • u) (s • u) = s^2 := by
    change dot (scale3 s u) (scale3 s u) = _
    rw [dot_scale_right, dot_comm, dot_scale_right, hu]
    ring
  dsimp only
  rw [Parametric.curvature_formula (by norm_num), correction_parts hz x hp _ _ _ defect_eq]
  change dot (area₁ x) (area₁ x) + dot (area₂ x) (area₂ x) +
    1/(4*1) * dot (area₃ x) (area₃ x) + _ = _
  rw [h₁, h₂, h₃, sphere _ _ hz.1.1, sphere _ _ hz.1.2, parts_pair hz]
  simp only [← sub_eq_add_neg]
  ring

end CoeffBack
end Hopf.Ambient.Reduction.Auxiliary
