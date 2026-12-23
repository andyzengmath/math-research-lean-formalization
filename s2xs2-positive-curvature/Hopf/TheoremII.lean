import Hopf.EquatorialGeometry
import Hopf.PlaneHessian

/-!
# The first deformation on the product of spheres

Theorem II in centered charts, with plane velocities modulo changes of
basis. The flat torus, the sign, the classification of zero planes and
the rank-six Hessian all hold on one time interval.
-/

noncomputable section
namespace Hopf.Ambient.Deformation
open Cheeger

attribute [local irreducible] sec heightSq normalForm frameSpeed equatorVelocity

/-- The sign, equality cases, flat totally geodesic torus and normal Hessian, in
centered charts and on arbitrary ordered independent tangent generators. -/
theorem theoremII :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → t ≠ 0 →
      Admissible t 0 ∧
      (∀ p : E, unitSphereProduct p → aligned eC p → FlatGeodesic t p) ∧
      (∀ z : Frame ℝ, 0 ≤ sec t 0 z ∧
        (sec t 0 z = 0 ↔ heightSq (columns z) = 0) ∧
        (∀ hz : heightSq (columns z) = 0, NormalHessian t z ∧ PlaneHessian t hz)) ∧
      ∀ x : ℝ → Frame ℝ, ∀ hx : FrameCurve x, ∀ hz : heightSq (columns (x 0)) = 0,
        let f := fun s ↦ sec t 0 (x s)
        let v := heights (frameSpeed x)
        deriv f 0 = 0 ∧ deriv (deriv f) 0 = normalForm t (x 0) v v ∧
          deriv (deriv f) 0 = planeHessian t hz (planeSpeed hx) (planeSpeed hx) ∧
          (0 < deriv (deriv f) 0 ↔ ¬ equatorVelocity (x 0) (frameSpeed x)) := by
  obtain ⟨d,hd,A⟩ := first_deformation
  obtain ⟨β,r,_,hr,B⟩ := normal_hessian
  refine ⟨min d r, lt_min hd hr, fun t ht ne ↦ ?_⟩
  obtain ⟨sd,sr⟩ := lt_min_iff.mp ht
  obtain ⟨ha,h⟩ := A t sd
  have hn (z : Frame ℝ) : 0 ≤ sec t 0 z := (h z).2.1
  have normal (z : Frame ℝ) (hz : heightSq (columns z) = 0) : NormalHessian t z :=
    ((B t sr ne).2 z hz).1
  refine ⟨ha, fun _ ↦ flat_geodesic ha,
    fun z ↦ ⟨hn z, ?_, fun hz ↦ ⟨normal z hz, plane_hessian hz (normal z hz)⟩⟩, ?_⟩
  · rw [(h z).2.2, heightSq_zero, or_iff_right (fun h₀ ↦ ne h₀.1)]
    rfl
  · intro x hx hz
    obtain ⟨first,second⟩ := second_normal ha hn hx hz
    exact ⟨first, second, plane_second ha hn hx hz,
      normal_second_positive ha hn hx hz (normal _ hz)⟩

end Hopf.Ambient.Deformation
