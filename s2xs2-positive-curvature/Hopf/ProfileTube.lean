import Hopf.ProfileLocal
import Hopf.ProfileCompactTube

/-!
# A fixed open normal tube on the unoriented plane bundle
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Cheeger.Parametric

variable {b : ℝ}

def domainTube (hb : Window directions b) (r : ℝ) : Set Plane :=
  Tube.tubeImage (fun z v ↦ project hb (z,v)) r

theorem tube_eq (hb : Window directions b) (r : ℝ) :
    domainTube hb r = project hb '' {p | ‖p.2‖ < r} := by
  ext P
  simp only [domainTube, Tube.tubeImage, Set.mem_ofPred_eq, Set.mem_image, Prod.exists]

theorem flat_inside (hb : Window directions b) {r : ℝ} (hr : 0 < r)
    {P : Plane} (hp : Flat P) : P ∈ domainTube hb r := by
  obtain ⟨z,rfl⟩ := (anchorPlane_iff P).mp hp
  exact ⟨z, 0, by simpa using hr, project_zero _ _⟩

theorem anchor_fibers (z y : Axes) :
    anchorPlane z = anchorPlane y ↔ z = y ∨ z = reverseAxis y := by
  rw [anchorPlane_eq]
  simp only [Subtype.ext_iff, Prod.ext_iff, reverseAxis, flipAxis, and_or_left]

/-- In a uniform disk the parametrization is unique up to simultaneous reversal.
Every smaller open disk maps to an open neighborhood of the entire flat locus. -/
theorem normal_tube (hb : Window directions b) :
    ∃ d : ℝ, 0 < d ∧ (∀ r : ℝ, r ≤ d → IsOpen (domainTube hb r)) ∧
      ∀ p q : Points, ‖p.2‖ < d → ‖q.2‖ < d → project hb p = project hb q →
        p = q ∨ p = reversal q := by
  let : CompactSpace Axes := axes_compact
  have hf (z y : Axes) (he : project hb (z,0) = project hb (y,0)) :
      (z,(0 : Four)) = (y,0) ∨ (z,(0 : Four)) = reversal (y,0) := by
    simpa only [project_zero, anchor_fibers, reversal, map_zero, Prod.mk.injEq,
      and_true] using he
  obtain ⟨d,hd,ho,hi⟩ := compact_tube (project hb) reversal reversal_continuous
    (project_flip hb) (fun _ ↦ project_continuous directions_normal hb (by simpa using hb.size))
    hf (fun z ↦ (project_local directions_normal hb z).1)
    (fun z ↦ (project_local directions_normal hb z).2)
  exact ⟨d,hd,fun r hr ↦ (tube_eq hb r).symm ▸ ho r hr,hi⟩

end Hopf.Ambient.Reduction
