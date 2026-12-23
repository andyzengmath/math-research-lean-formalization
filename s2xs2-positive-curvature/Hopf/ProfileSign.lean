import Hopf.ProfileScreen

/-!
# Reversing the oriented axis in the transverse coordinates
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

def flipAxis (z : Anchor) : Anchor := (z.1, -z.2)

def flipFrame : Columns →L[ℝ] Columns :=
  (ContinuousLinearMap.id ℝ E).prodMap (-ContinuousLinearMap.id ℝ (E × E))

def flipFour : Four →L[ℝ] Four :=
  let I := ContinuousLinearMap.id ℝ ℝ
  I.prodMap (I.prodMap (I.prodMap (-I)))

theorem flipFrame_apply (q : Columns) : flipFrame q = (q.1, -q.2.1, -q.2.2) := rfl

theorem flipFour_apply (v : Four) : flipFour v = (v.1, v.2.1, v.2.2.1, -v.2.2.2) := rfl

private theorem dot_neg_right (x y : Vec) : dot x (-y) = -dot x y := by
  simp [dot]
  ring

private theorem dot_neg_left (x y : Vec) : dot (-x) y = -dot x y := by
  rw [dot_comm, dot_neg_right, dot_comm]

private theorem cross_neg_left (x y : Vec) : cross (-x) y = -cross x y := by
  ext <;> simp [cross] <;> ring

private theorem cross_neg_right (x y : Vec) : cross x (-y) = -cross x y := by
  ext <;> simp [cross] <;> ring

theorem flip_mem {z : Anchor} (hz : z ∈ anchors) : flipAxis z ∈ anchors := by
  refine ⟨hz.1, ?_, ?_, ?_⟩ <;>
    simp [flipAxis, dot_neg_left, dot_neg_right, hz.2.1, hz.2.2.1, hz.2.2.2]

theorem origin_flip (z : Anchor) : origin (flipAxis z) = flipFrame (origin z) := by
  ext <;> simp [origin, flipFrame_apply, flipAxis, dColumn, eColumn, axial,
    torusVector, scale3, cross_neg_left]

private theorem orbitAdj_neg (p u : E) : orbitAdj p (-u) = -orbitAdj p u := by
  change cross p.1 (-u.1) + cross p.2 (-u.2) = -(cross p.1 u.1 + cross p.2 u.2)
  rw [cross_neg_right, cross_neg_right, neg_add]

private theorem solve3_neg (p : E) (w : Vec) : solve3 p (-w) = -solve3 p w := by
  dsimp only [solve3]
  rw [dot_neg_right, dot_neg_right]
  ext <;> simp [scale3, add3, div_eq_mul_inv] <;> ring

private theorem orbit_neg (p : E) (w : Vec) : orbit p (-w) = -orbit p w :=
  Prod.ext (cross_neg_left _ _) (cross_neg_left _ _)

private theorem flags_neg (p u : E) : flags p (-u) = -flags p u := by
  have e : (lift p (-u)).1 = -(lift p u).1 := by
    change -u - orbit p (solve3 p (orbitAdj p (-u))) = -(u - orbit p (solve3 p (orbitAdj p u)))
    rw [orbitAdj_neg, solve3_neg, orbit_neg]
    abel
  unfold flags
  rw [e]
  exact Prod.ext (cross_neg_right _ _) (cross_neg_right _ _)

private theorem flagAreas_neg (a b : E) : flagAreas (-a) (-b) = flagAreas a b := by
  simp only [flagAreas, Prod.fst_neg, Prod.snd_neg, ← neg_add,
    cross_neg_left, cross_neg_right, neg_neg]

/-- Each sphere equation triple retains its unit equation and negates its two tangencies. -/
private def flipSphere : E →L[ℝ] E :=
  let T := (ContinuousLinearMap.id ℝ ℝ).prodMap (-ContinuousLinearMap.id ℝ (ℝ × ℝ))
  T.prodMap T

private theorem sphere_flip (q : Columns) :
    sphereEquations (flipFrame q) = flipSphere (sphereEquations q) := by
  change ((_, dot q.1.1 (-q.2.1.1), dot q.1.1 (-q.2.2.1)),
    (_, dot q.1.2 (-q.2.1.2), dot q.1.2 (-q.2.2.2))) = _
  simp only [dot_neg_right]
  rfl

private theorem screen_neg_axis (p : E) (m : Vec) (A : Total) :
    screen p (-m) A = flipFour (screen p m A) := by
  rw [flipFour_apply]
  simp [screen, cross_neg_left, dot_neg_left]

private theorem level_flip (z : Anchor) (q : Columns) :
    levelEquations z.1 (-z.2) (flipFrame q) =
      (flipSphere.prodMap flipFour) (levelEquations z.1 z.2 q) := by
  apply Prod.ext (sphere_flip q)
  change screen z.1 (-z.2) (flagAreas (flags q.1 (-q.2.1)) (flags q.1 (-q.2.2))) =
    flipFour (screen z.1 z.2 (flagAreas (flags q.1 q.2.1) (flags q.1 q.2.2)))
  rw [flags_neg, flags_neg, flagAreas_neg, screen_neg_axis]

/-- Reversing the axis negates just the fourth quotient velocity on the frame tangent space. -/
theorem screen_flip {z : Anchor} (hz : z ∈ anchors) {u : Columns} {v : Four}
    (h : screenRate z u = (0,v)) :
    screenRate (flipAxis z) (flipFrame u) = (0,flipFour v) := by
  have hd := (denominator_pos z.1 hz.1).ne'
  let L := flipSphere.prodMap flipFour
  have eq : levelEquations z.1 (-z.2) ∘ flipFrame = L ∘ levelEquations z.1 z.2 :=
    funext (level_flip z)
  have f := (level_smooth z.1 z.2 (q := origin z) hd).differentiableAt (by simp)
  have g := (level_smooth z.1 (-z.2) (q := flipFrame (origin z)) hd).differentiableAt (by simp)
  have a := g.hasFDerivAt.comp (origin z) flipFrame.hasFDerivAt
  have b := L.hasFDerivAt.comp (origin z) f.hasFDerivAt
  rw [eq] at a
  have e := DFunLike.congr_fun (a.unique b) u
  change fderiv ℝ (levelEquations z.1 (-z.2)) (flipFrame (origin z)) (flipFrame u) =
    L (screenRate z u) at e
  rw [h] at e
  unfold screenRate
  rw [origin_flip]
  exact e.trans (Prod.ext (map_zero flipSphere) rfl)

end Hopf.Ambient.Reduction
