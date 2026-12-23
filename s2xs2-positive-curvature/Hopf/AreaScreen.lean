import Hopf.FlagVelocity

/-!
# Four scalar equations for the area triple

The testing point and axis are fixed. We use a neighborhood on which projection
onto the two initial radial lines detects both sphere areas. One of the rotation
momenta there detects the component missed by projection to the initial plane.
-/

noncomputable section
namespace Hopf.Ambient.Cheeger

abbrev Four := ℝ × ℝ × ℝ × ℝ

def screen (p : E) (m : Vec) : Total →ₗ[ℝ] Four where
  toFun z := (dot p.1 z.1.1, dot p.2 z.1.2, dot p.1 z.2, dot (cross m p.1) z.2)
  map_add' u v := by ext <;> simp [dot] <;> ring
  map_smul' r u := by ext <;> simp [dot] <;> ring

def visible (p : E) (m : Vec) (q A B : E) : Prop :=
  dot p.1 q.1 ≠ 0 ∧ dot p.2 q.2 ≠ 0 ∧
    (dot m (A.1 + A.2) ≠ 0 ∨ dot m (B.1 + B.2) ≠ 0)

end Hopf.Ambient.Cheeger
