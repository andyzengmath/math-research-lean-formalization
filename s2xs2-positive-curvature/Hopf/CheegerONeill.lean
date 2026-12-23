import Hopf.CheegerGauss
import Hopf.CheegerSplitting
import Hopf.Constraints

/-!
# O'Neill's numerator for a scaled Cheeger presentation

Differentiating a horizontal lift determines the vertical bracket. At a scaled
pair of unit spheres, the symmetric part of the remainder is radial.
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient.Cheeger.Parametric

structure SubmersionData (q : E → E) (Y : E → E → Total) : Prop where
  smooth : ContDiff ℝ ∞ q
  fields : ∀ u, ContDiff ℝ ∞ (Y u)
  projection : ∀ u z, (Y u z).1 + orbit (q z) (Y u z).2 = fderiv ℝ q z u
  tangent : ∀ u z, tangentAt (q z) (Y u z).1
  moment : ∀ u z, orbitAdj (q z) (Y u z).1 = (2 : ℝ) • (Y u z).2

def bracket (Y : E → E → Total) (u v : E) : Vec :=
  twist (omega Y u) (omega Y v) u v 0

variable {q : E → E} {Y : E → E → Total} {H : E → Form} {k a : ℝ} {p : E}

private theorem SubmersionData.derivatives (d : SubmersionData q Y) (u v z : E) :
    let X := Y u z
    let W := Y v z
    let B := second Y u v z
    B - second Y v u z = vertical (q z) (twist (omega Y u) (omega Y v) u v z) ∧
    (∀ b, pair B (vertical (q z) b) = dot (defect X W) b) ∧
    dot (q z).1 B.1.1 = -dot X.1.1 W.1.1 ∧ dot (q z).2 B.1.2 = -dot X.1.2 W.1.2 :=
  lift_derivatives q Y d.smooth d.fields d.projection d.tangent d.moment u v z

theorem SubmersionData.torsion (d : SubmersionData q Y) (u v w z : E) :
    pair (second Y u v z) (Y w z) = pair (second Y v u z) (Y w z) := by
  rw [← sub_eq_zero, ← pair_sub, (d.derivatives u v z).1, pair_symm]
  exact horizontal_orthogonal (d.moment w z) _

theorem bracket_pair (d : SubmersionData q Y) (u v : E) (b : Vec) :
    pair (vertical (q 0) (bracket Y u v)) (vertical (q 0) b) =
      2 * dot (defect (Y u 0) (Y v 0)) b := by
  rw [bracket, ← (d.derivatives u v 0).1, pair_sub, (d.derivatives u v 0).2.1,
    (d.derivatives v u 0).2.1, defect_swap (Y u 0) (Y v 0)]
  simp [dot]
  ring

private theorem remainder_skew (d : SubmersionData q Y) (h : Presentation H Y k) (u v : E) :
    remainder H Y u v - remainder H Y v u = vertical (q 0) (bracket Y u v) := by
  rw [remainder, remainder, h.symmetry v u, sub_sub_sub_cancel_right]
  exact (d.derivatives u v 0).1

private theorem remainder_data (d : SubmersionData q Y) (u v : E) :
    let X := Y u 0
    let W := Y v 0
    let R := remainder H Y u v
    (∀ b, pair R (vertical (q 0) b) = dot (defect X W) b) ∧
    dot (q 0).1 R.1.1 = -dot X.1.1 W.1.1 ∧ dot (q 0).2 R.1.2 = -dot X.1.2 W.1.2 := by
  obtain ⟨_, hv, hs, ht⟩ := d.derivatives u v 0
  have hm := d.moment (gamma H 0 u v) 0
  have hf := d.tangent (gamma H 0 u v) 0
  have sub (x y z : Vec) : dot x (y - z) = dot x y - dot x z := by simp [dot]; ring
  refine ⟨fun b ↦ ?_, ?_⟩
  · rw [remainder, pair_sub, horizontal_orthogonal hm, sub_zero, hv]
  · simp only [remainder, Prod.fst_sub, Prod.snd_sub, sub, hf.1, hf.2, hs, ht, sub_zero,
      and_self]

private theorem averaged_radial {u v x y s : Vec}
    (hu : dot s u = -dot x y) (hv : dot s v = -dot y x) :
    dot s ((1/2 : ℝ) • (u + v)) = -dot x y := by
  change dot s (scale3 (1/2) (add3 u v)) = _
  rw [dot_scale_right, dot_add_right, hu, hv, dot_comm y]
  ring

private theorem remainder_symmetric (d : SubmersionData q Y) (h : Presentation H Y k)
    (hp : unitSphereProduct p) (ha : a ≠ 0) (hq : q 0 = a • p)
    (hd : ∀ w, tangentAt p w → fderiv ℝ q 0 w = a • w) (u v : E) :
    (1/2 : ℝ) • (remainder H Y u v + remainder H Y v u) =
      a⁻¹ • normalPart p (Y u 0) (Y v 0) := by
  obtain ⟨hv, hs, ht⟩ := remainder_data (H := H) d u v
  obtain ⟨hv', hs', ht'⟩ := remainder_data (H := H) d v u
  rw [hq] at hv hs ht hv' hs' ht'
  refine radial_identification hp ha _ _ _ (fun w ↦ Y w 0) ?_ ?_ ?_
    (averaged_radial hs hs') (averaged_radial ht ht')
  · intro w hw
    rw [← hq, d.projection, hd w hw]
  · intro w _
    rw [pair_smul, pair_add, h.orthogonal, h.orthogonal]
    ring
  · intro b
    rw [pair_smul, pair_add, hv, hv', defect_swap (Y u 0) (Y v 0)]
    simp [dot]
    ring

private theorem commutator_pair (d : SubmersionData q Y) (u v : E) :
    let T := vertical (q 0) (bracket Y u v)
    pair (commutator Y u v) (Y u 0) = 1/2 * pair T T + 1/2 * crossSq (Y u 0).2 (Y v 0).2 := by
  dsimp only
  rw [bracket_pair d, crossSq, bracket, commutator, moving_commutator Y d.fields]
  ring

theorem oneill (d : SubmersionData q Y) (h : Presentation H Y k)
    (hp : unitSphereProduct p) (ha : a ≠ 0) (hq : q 0 = a • p)
    (hd : ∀ w, tangentAt p w → fderiv ℝ q 0 w = a • w) (u v : E) :
    let X := Y u 0
    let W := Y v 0
    let T := vertical (q 0) (bracket Y u v)
    curvNum (H 0) (fderiv ℝ (fderiv ℝ H) 0) (gamma H 0) u v =
      k * ((a ^ 2)⁻¹ * areas X W + 1/2 * crossSq X.2 W.2 + 3/4 * pair T T) := by
  have sym := remainder_symmetric d h hp ha hq hd
  have area := radial_areas hp a _ _ _ _ _ _ _ (sym u u) (sym v v) (sym u v)
    (remainder_skew d h u v)
  dsimp only
  rw [h.gauss, commutator_pair d]
  congr 1
  linarith only [area]

end Hopf.Ambient.Cheeger.Parametric
