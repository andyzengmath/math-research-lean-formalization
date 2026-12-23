import Hopf.LiftGauss

/-!
# Normal and vertical terms of the Cheeger lift

The symmetric part of the residual takes its values in the two radial
lines. Its skew part is vertical and its pairing is determined by the
three cross products upstairs.
-/

noncomputable section
namespace Hopf.Ambient.Cheeger

attribute [local irreducible] chartMetric gForm field position

def curl (p u v : E) : Vec := twist (omega (field p) u) (omega (field p) v) u v 0

theorem position_center (p : E) : position p 0 = p := by
  rw [position, map_zero, chart_zero]

theorem residual_skew {p : E} (hp : unitSphereProduct p) (u v : E) :
    residual p u v - residual p v u = vertical p (curl p u v) := by
  rw [residual, residual, connection_symm hp v u, sub_sub_sub_cancel_right,
    (field_derivatives hp u v 0).1, position_center]
  rfl

private theorem residual_data {p : E} (hp : unitSphereProduct p) (u v : E) :
    let X := field p u 0
    let Y := field p v 0
    let R := residual p u v
    (∀ a, pair R (vertical p a) = dot (defect X Y) a) ∧
    dot p.1 R.1.1 = -dot X.1.1 Y.1.1 ∧ dot p.2 R.1.2 = -dot X.1.2 Y.1.2 := by
  obtain ⟨_, h, hs, ht⟩ := field_derivatives hp u v 0
  have hm := field_moment hp (connection p u v) 0
  have hf := field_perp hp (connection p u v) 0
  rw [position_center] at hm hf h hs ht
  have sub (x y z : Vec) : dot x (y - z) = dot x y - dot x z := by simp [dot]; ring
  refine ⟨fun a ↦ ?_, ?_⟩
  · rw [residual, pair_sub, horizontal_orthogonal hm, sub_zero, h]
  · simp only [residual, Prod.fst_sub, Prod.snd_sub, sub, hf.1, hf.2, hs, ht, sub_zero,
      and_self]

private theorem averaged {u v x y p : Vec}
    (a : dot p u = -dot x y) (b : dot p v = -dot y x) :
    dot p ((1/2 : ℝ) • (u + v)) = -dot x y := by
  change dot p (scale3 (1/2) (add3 u v)) = _
  rw [dot_scale_right, dot_add_right, a, b, dot_comm y]
  ring

theorem residual_symmetric {p : E} (hp : unitSphereProduct p) (u v : E) :
    (1/2 : ℝ) • (residual p u v + residual p v u) =
      normalPart p (field p u 0) (field p v 0) := by
  obtain ⟨h, hs, ht⟩ := residual_data hp u v
  obtain ⟨h', hs', ht'⟩ := residual_data hp v u
  refine normal_identification hp _ _ _ ?_ ?_ (averaged hs hs') (averaged ht ht')
  · intro w hw
    rw [pair_smul, pair_add, ← field_center hw, residual_orthogonal hp, residual_orthogonal hp]
    ring
  · intro a
    rw [pair_smul, pair_add, h, h', defect_swap (field p u 0) (field p v 0)]
    simp [dot]
    ring

theorem curl_pairing {p : E} (hp : unitSphereProduct p) (u v : E) (a : Vec) :
    pair (vertical p (curl p u v)) (vertical p a) =
      2 * dot (defect (field p u 0) (field p v 0)) a := by
  rw [← residual_skew hp, pair_sub, (residual_data hp u v).1, (residual_data hp v u).1,
    defect_swap (field p u 0) (field p v 0)]
  simp [dot]
  ring

theorem comm_pair {p : E} (hp : unitSphereProduct p) (u v : E) :
    pair (comm p u v) (field p u 0) =
      1/2 * pair (vertical p (curl p u v)) (vertical p (curl p u v)) +
        1/2 * crossSq (field p u 0).2 (field p v 0).2 := by
  rw [curl_pairing hp, crossSq, curl, comm, moving_commutator (field p) (field_smooth hp)]
  ring

theorem lift_curvature {p : E} (hp : unitSphereProduct p) (u v : E) :
    let X := field p u 0
    let Y := field p v 0
    let T := vertical p (curl p u v)
    numerator p u v = 3/2 * (areas X Y + 1/2 * crossSq X.2 Y.2 + 3/4 * pair T T) := by
  have h := split_areas hp _ _ _ _ _ _ _ (residual_symmetric hp u u)
    (residual_symmetric hp v v) (residual_symmetric hp u v) (residual_skew hp u v)
  rw [gauss_numerator hp, comm_pair hp]
  linarith only [h]

end Hopf.Ambient.Cheeger
