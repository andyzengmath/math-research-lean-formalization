import Hopf.AngularJets
import Hopf.JetDirections

/-!
# A pointwise derivative test for Theorem I

At each equatorial base pair use the angular frame. The velocities
from the two simultaneous rotations span the exceptional subspace.
The remaining tests use four fixed coordinate vectors, with the same
choice on the diagonal and antidiagonal.
-/

namespace Hopf.Ambient.Deformation
open Cheeger

/-- The same twenty equalities at every point of the product of equators. -/
def RotationJets : Prop :=
  ∀ p : E, ∀ hp : unitSphereProduct p, ∀ hs : zs p = 0, ∀ ht : zt p = 0,
    DirectionalJets (equatorFrame p hp hs ht)

theorem angular_tilts (p : E) (hp : unitSphereProduct p) (hs : zs p = 0) (ht : zt p = 0) :
    let z := equatorFrame p hp hs ht
    tiltA p ∈ tiltHeights z ∧ tiltB p ∈ tiltHeights z := by
  obtain ⟨u,hu,eu⟩ := tiltA_realized p hp hs ht
  obtain ⟨v,hv,ev⟩ := tiltB_realized p hp hs ht
  dsimp only
  rw [← tiltHeights_range (angular_height p hp hs ht)]
  exact ⟨⟨⟨u,hu⟩,eu⟩,⟨⟨v,hv⟩,ev⟩⟩

theorem rotation_jets_iff : RotationJets ↔ EquatorialJets := by
  rw [← angular_jets_iff]
  have eq (p : E) (hp : unitSphereProduct p) (hs : zs p = 0) (ht : zt p = 0) :=
    directional_jets_iff (angular_height p hp hs ht) (angular_normal p hp hs ht)
      (angular_tilts p hp hs ht).1 (angular_tilts p hp hs ht).2
  exact ⟨fun h p hp hs ht ↦ (eq p hp hs ht).mp (h p hp hs ht),
    fun h p hp hs ht ↦ (eq p hp hs ht).mpr (h p hp hs ht)⟩

/-- One multiplier and one radius for all times and independent tangent pairs. -/
theorem scaled_control_of_rotation_jets (h : RotationJets) : ScaledControl :=
  low_control_iff_scaled.mp
    (equatorial_control_iff_low.mp (equatorial_control_of_jets (rotation_jets_iff.mp h)))

theorem theoremI_of_rotation_jets (h : RotationJets) : CurvatureConclusion :=
  theoremI_of_equatorial_jets (rotation_jets_iff.mp h)

end Hopf.Ambient.Deformation
