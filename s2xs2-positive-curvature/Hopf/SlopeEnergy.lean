import Hopf.SlopeCoordinates

/-!
# Orthogonal channels for the background area energy

At a unit anchor, the sum and difference of the two sphere points are orthogonal
to one another and to the axis. The calculation of the inverse-inertia square
also applies when one of these directions vanishes.
-/

noncomputable section
namespace Hopf.Ambient.Slope
open Cheeger Deformation

private def components (z : Anchor) (a b r : ℝ) : Vec :=
  a • (z.1.1 - z.1.2) + b • (z.1.1 + z.1.2) + r • z.2

private theorem dot_add (u v w : Vec) : dot u (v + w) = dot u v + dot u w :=
  dot_add_right u v w

private theorem dot_smul (u v : Vec) (s : ℝ) : dot u (s • v) = s * dot u v :=
  dot_scale_right s u v

private theorem dot_sub (u v w : Vec) : dot u (v - w) = dot u v - dot u w := by
  simp [dot]
  ring

private theorem dot_components (u : Vec) (z : Anchor) (a b r : ℝ) :
    dot u (components z a b r) =
      a * (dot u z.1.1 - dot u z.1.2) + b * (dot u z.1.1 + dot u z.1.2) + r * dot u z.2 := by
  simp only [components, dot_add, dot_smul, dot_sub]

private theorem component_pairings {z : Anchor} (hz : z ∈ anchors) (a b r : ℝ) :
    let C := dot z.1.1 z.1.2
    let w := components z a b r
    dot z.1.1 w = a * (1-C) + b * (1+C) ∧
    dot z.1.2 w = -a * (1-C) + b * (1+C) ∧ dot z.2 w = r := by
  obtain ⟨⟨hx, hy⟩, hm, hmx, hmy⟩ := hz
  simp only [dot_components, dot_comm z.1.2 z.1.1, dot_comm z.1.1 z.2, dot_comm z.1.2 z.2,
    hx, hy, hm, hmx, hmy]
  constructor
  · ring
  constructor <;> ring

private theorem component_square {z : Anchor} (hz : z ∈ anchors) (a b r : ℝ) :
    let C := dot z.1.1 z.1.2
    let w := components z a b r
    dot w w = 2 * (1-C) * a^2 + 2 * (1+C) * b^2 + r^2 := by
  let w := components z a b r
  obtain ⟨hx, hy, hm⟩ := component_pairings hz a b r
  change dot w (components z a b r) = _
  rw [dot_components, dot_comm w z.1.1, dot_comm w z.1.2, dot_comm w z.2, hx, hy, hm]
  ring

private theorem component_solve_square {z : Anchor} (hz : z ∈ anchors) (a b r : ℝ) :
    let C := dot z.1.1 z.1.2
    let w := components z a b r
    dot w (solve3 z.1 w) = 2 * (1-C) * a^2 / (3+C) + 2 * (1+C) * b^2 / (3-C) + r^2/4 := by
  let C := dot z.1.1 z.1.2
  let w := components z a b r
  have hd : denominator z.1 = (3+C)*(3-C) := by
    unfold denominator
    dsimp [C]
    ring
  have hn := (denominator_pos z.1 hz.1).ne'
  rw [hd, mul_ne_zero_iff] at hn
  obtain ⟨hx, hy, _⟩ := component_pairings hz a b r
  change dot z.1.1 w = a * (1-C) + b * (1+C) at hx
  change dot z.1.2 w = -a * (1-C) + b * (1+C) at hy
  have hw : dot w w = 2 * (1-C) * a^2 + 2 * (1+C) * b^2 + r^2 := component_square hz a b r
  change dot w ((1/4 : ℝ) • (w + (((3*dot z.1.1 w + C*dot z.1.2 w) / denominator z.1) • z.1.1 +
    ((C*dot z.1.1 w + 3*dot z.1.2 w) / denominator z.1) • z.1.2))) = _
  simp only [dot_smul, dot_add, dot_comm w z.1.1, dot_comm w z.1.2, hx, hy, hw, hd]
  change _ = 2 * (1-C) * a^2 / (3+C) + 2 * (1+C) * b^2 / (3-C) + r^2/4
  field_simp [hn.1, hn.2]
  ring

/-- Decompose the area energy along the difference, sum, and axial directions. -/
theorem energy_split {z : Anchor} (hz : z ∈ anchors) (h k A G r : ℝ) :
    let p := z.1
    let C := dot p.1 p.2
    energy p ((-h-k) • p.1) ((h-k) • p.2) (rotationArea p z.2 A G r) =
      channel C h A + channel (-C) k G + 5/4*r^2 := by
  have hsum : (-h-k) • z.1.1 + (h-k) • z.1.2 + rotationArea z.1 z.2 A G r =
      components z (-h-A/4) (-k-G/4) r := by
    ext <;> dsimp [components, rotationArea] <;> ring
  have hrot : rotationArea z.1 z.2 A G r = components z (-A/4) (-G/4) r := rfl
  have sphere (x : Vec) (s : ℝ) (hx : dot x x = 1) : dot (s • x) (s • x) = s^2 := by
    rw [dot_smul, dot_comm (s • x) x, dot_smul, hx]
    ring
  dsimp only
  rw [energy, hsum, hrot, component_solve_square hz, component_square hz,
    sphere _ _ hz.1.1, sphere _ _ hz.1.2]
  unfold channel
  ring

end Hopf.Ambient.Slope
