import Hopf.Lift

/-!
# Decomposing the derivative of a horizontal lift

The symmetric part left over after the tangential component has been
subtracted is radial in the two sphere factors. Its contribution to the
Gauss equation is the sum of their two squared areas.
-/

noncomputable section
namespace Hopf.Ambient.Cheeger

def normalPart (p : E) (X Y : Total) : Total :=
  ((-dot X.1.1 Y.1.1 • p.1, -dot X.1.2 Y.1.2 • p.2), 0)

def crossSq (x y : Vec) : ℝ := dot (cross x y) (cross x y)

def areas (X Y : Total) : ℝ := crossSq X.1.1 Y.1.1 + crossSq X.1.2 Y.1.2

theorem normal_pair (p : E) (X Y Z : Total) :
    pair (normalPart p X Y) Z =
      -dot X.1.1 Y.1.1 * dot p.1 Z.1.1 - dot X.1.2 Y.1.2 * dot p.2 Z.1.2 := by
  simp [normalPart, pair, dot6, dot, smul_eq_mul]
  ring

theorem normal_orthogonal (p : E) (X Y Z : Total) (hz : tangentAt p Z.1) :
    pair (normalPart p X Y) Z = 0 := by
  rw [normal_pair, hz.1, hz.2]
  ring

theorem normal_coords {p : E} (hp : unitSphereProduct p) (X Y : Total) :
    dot p.1 (normalPart p X Y).1.1 = -dot X.1.1 Y.1.1 ∧
    dot p.2 (normalPart p X Y).1.2 = -dot X.1.2 Y.1.2 := by
  change dot p.1 (scale3 _ p.1) = _ ∧ dot p.2 (scale3 _ p.2) = _
  rw [dot_scale_right, dot_scale_right, hp.1, hp.2, mul_one, mul_one]
  exact ⟨rfl, rfl⟩

theorem pair_lift (q : E) (u : E) (Z : Total) (h : ∀ a, pair Z (vertical q a) = 0) :
    pair Z (lift q u) = dot6 Z.1 u := by
  let a := solve3 q (orbitAdj q u)
  have eq : lift q u = (u, 0) + vertical q a := by
    simp [lift, a, vertical, sub_eq_add_neg, Prod.mk_add_mk]
  rw [eq, pair_add_right, h]
  simp [pair, dot]

theorem horizontal_orthogonal {p : E} {Z : Total}
    (hz : orbitAdj p Z.1 = (2 : ℝ) • Z.2) (a : Vec) : pair Z (vertical p a) = 0 := by
  rw [pair_vertical, hz, dot_comm Z.2]
  change 2 * dot a Z.2 - dot a (scale3 2 Z.2) = 0
  rw [dot_scale_right, sub_self]

private theorem zero_of_orthogonal (p : E) (Z : Total) (ht : tangentAt p Z.1)
    (hh : ∀ w, tangentAt p w → pair Z (lift p w) = 0)
    (hv : ∀ a, pair Z (vertical p a) = 0) : Z = 0 := by
  have hx := hh Z.1 ht
  rw [pair_lift p _ _ hv] at hx
  have h₁ : Z.1 = 0 := by
    by_contra hn
    exact (dot6_self_pos Z.1 hn).ne' hx
  have h₂ := hv Z.2
  simp [vertical, pair, h₁, dot6, show ∀ v : Vec, dot 0 v = 0 by intro v; simp [dot]] at h₂
  exact Prod.ext h₁ ((dot_zero_iff _).mp h₂)

theorem normal_identification {p : E} (hp : unitSphereProduct p) (X Y Z : Total)
    (ht : ∀ w, tangentAt p w → pair Z (lift p w) = 0)
    (hv : ∀ a, pair Z (vertical p a) = 0)
    (h₁ : dot p.1 Z.1.1 = -dot X.1.1 Y.1.1)
    (h₂ : dot p.2 Z.1.2 = -dot X.1.2 Y.1.2) : Z = normalPart p X Y := by
  let N := normalPart p X Y
  have vv (a : Vec) : pair N (vertical p a) = 0 := by
    apply normal_orthogonal
    have h := orbit_tangent p a
    have neg (x y : Vec) : dot x (-y) = -dot x y := by simp [dot]; ring
    change dot p.1 (-(orbit p a).1) = 0 ∧ dot p.2 (-(orbit p a).2) = 0
    rw [neg, neg, h.1, h.2, neg_zero]
    exact ⟨rfl, rfl⟩
  apply sub_eq_zero.mp
  apply zero_of_orthogonal p
  · have sub (x y z : Vec) : dot x (y-z) = dot x y - dot x z := by simp [dot]; ring
    obtain ⟨a, b⟩ := normal_coords hp X Y
    change dot p.1 (Z.1.1 - N.1.1) = 0 ∧ dot p.2 (Z.1.2 - N.1.2) = 0
    simp only [N, sub, a, b, h₁, h₂, sub_self, and_self]
  · intro w hw
    have hn : pair N (w, 0) = 0 := normal_orthogonal p X Y _ hw
    have hN : dot6 N.1 w = 0 := by simpa [pair, dot] using hn
    rw [pair_sub, ht w hw, pair_lift p _ N vv, hN, sub_self]
  · intro a
    rw [pair_sub, hv, vv, sub_self]

theorem lagrange (x y : Vec) :
    crossSq x y = dot x x * dot y y - (dot x y)^2 := by
  unfold crossSq cross dot
  ring

theorem normal_areas {p : E} (hp : unitSphereProduct p) (X Y : Total) :
    pair (normalPart p Y Y) (normalPart p X X) -
    pair (normalPart p X Y) (normalPart p X Y) = areas X Y := by
  obtain ⟨a, b⟩ := normal_coords hp X X
  obtain ⟨c, d⟩ := normal_coords hp X Y
  rw [normal_pair, normal_pair, a, b, c, d, areas, lagrange, lagrange]
  ring

/-- Subtracting the skew term in the second pairing contributes its square. -/
theorem split_areas {p : E} (hp : unitSphereProduct p) (X Y : Total)
    (P Q R S T : Total) (hP : (1/2 : ℝ) • (P + P) = normalPart p X X)
    (hQ : (1/2 : ℝ) • (Q + Q) = normalPart p Y Y)
    (hR : (1/2 : ℝ) • (R + S) = normalPart p X Y) (ht : R - S = T) :
    pair Q P - pair R S = areas X Y + 1/4 * pair T T := by
  rw [← normal_areas hp, ← hP, ← hQ, ← hR, ← ht]
  simp only [pair_smul, pair_smul_right, pair_add, pair_add_right, pair_sub, pair_sub_right,
    pair_symm S R]
  ring

end Hopf.Ambient.Cheeger
