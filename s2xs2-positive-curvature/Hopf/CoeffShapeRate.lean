import Hopf.CoeffRate
import Hopf.CoeffLower

/-!
# The metric derivative of the angular acceleration
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

open Surface

variable {g : Field} {P Q : E → Form} {a b k : Vec → ℝ} {z : Anchor}

private theorem symmetry (p i j : E) :
    acceleration p j i = acceleration p i j := by
  rw [acceleration,acceleration,dot_comm j.1,dot_comm j.2]

attribute [local irreducible] along across

theorem QuadPath.along_entry (h : QuadPath g P Q) (hz : z ∈ anchors) (i j l : Param) :
    fderiv ℝ P z.1 (along z i) (along z j) (along z l) +
      P z.1 (acceleration z.1 (along z i) (along z j)) (along z l) +
      P z.1 (acceleration z.1 (along z i) (along z l)) (along z j) = 0 := by
  have hd := ((line_tensor hz (h.first_smooth hz.1) i).clm_apply
    (line_along hz i j)).clm_apply (line_along hz i l)
  have he := hd.unique (show HasDerivAt
      (fun t ↦ P (angleLine z i t).1 (along (angleLine z i t) j) (along (angleLine z i t) l))
      0 0 from (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ h.angular_zero (angleLine_mem hz i t) j l))
  simp only [angleLine_zero,add_apply] at he
  rwa [h.first_symm hz.1 (along z j) _] at he

theorem ModeData.across_entry (h : ModeData g P Q a b k) (hz : z ∈ anchors) (i j n : Param) :
    fderiv ℝ P z.1 (along z i) (along z j) (across z n) +
      P z.1 (acceleration z.1 (along z i) (along z j)) (across z n) =
      mixedRate (cAxis z) (a z.2) (b z.2) i j n := by
  have hd := ((line_tensor hz (h.first_smooth hz.1) i).clm_apply
    (line_along hz i j)).clm_apply (hasDerivAt_const (0 : ℝ) (across z n))
  have he (t : ℝ) : P (angleLine z i t).1 (along (angleLine z i t) j) (across z n) =
      mixedEntry (cAxis (angleLine z i t)) (sAxis (angleLine z i t))
        (a z.2) (b z.2) j n := by
    have e : across z = across (angleLine z i t) := by unfold across; rfl
    rw [e,h.mixed (angleLine_mem hz i t)]
    rfl
  have hq := (mixed_derivative hz (a z.2) (b z.2) i j n).congr_of_eventuallyEq
    (Eventually.of_forall he)
  simpa only [angleLine_zero,map_zero,add_zero,add_apply] using hd.unique hq

theorem ModeData.time_pair (h : ModeData g P Q a b k) (hz : z ∈ anchors) (v : Four)
    (i j : Param) :
    let R := d eU (fun p ↦ rayAccel g z v p i j) 0
    tangentAt z.1 R ∧ (∀ l, half z.1 R (along z l) = 0) ∧
    ∀ n, half z.1 R (across z n) = shapePair (cAxis z) (sAxis z) (a z.2) (b z.2) i j n := by
  obtain ⟨ht,he⟩ := h.time_lower hz (h.first_smooth hz.1) (h.second_smooth hz.1) v i j
  refine ⟨ht,?_,?_⟩
  · intro l
    rw [he _ (along_tangent z l),lower_apply]
    have hj := h.along_entry hz j i l
    have hl := h.along_entry hz l i j
    rw [symmetry z.1 (along z i) (along z j)] at hj
    rw [symmetry z.1 (along z i) (along z l),symmetry z.1 (along z j) (along z l)] at hl
    linarith only [h.along_entry hz i j l,hj,hl]
  · intro n
    rw [he _ (across_tangent hz n),lower_apply,h.height hz,← shape_from_rates (cAxis_abs hz)]
    have hj := h.across_entry hz j i n
    rw [symmetry z.1 (along z i) (along z j)] at hj
    linarith only [h.across_entry hz i j n,hj]

end Hopf.Ambient.Reduction.Auxiliary
