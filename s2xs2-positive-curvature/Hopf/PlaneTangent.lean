import Hopf.BasisRate
import Hopf.EquatorVelocity

/-!
# Plane velocities modulo changes of the two generators

We take the linear quotient of the velocities of actual frame curves by
the four infinitesimal changes of basis. At an equatorial frame the six
heights descend to this quotient, with a two-dimensional kernel.
-/

noncomputable section
namespace Hopf.Ambient.Deformation
open Cheeger

def basisDirections (z : Frame ℝ) : Submodule ℝ (frameSpace z) :=
  LinearMap.range ((basisRate z).codRestrict (frameSpace z) (basisRate_mem z))

abbrev PlaneTangent (z : Frame ℝ) := frameSpace z ⧸ basisDirections z

theorem finrank_basisDirections (z : Frame ℝ) :
    Module.finrank ℝ (basisDirections z) = 4 := by
  have hi : Function.Injective ((basisRate z).codRestrict (frameSpace z) (basisRate_mem z)) :=
    fun _ _ h ↦ basisRate_injective z (congrArg Subtype.val h)
  rw [basisDirections, LinearMap.finrank_range_of_inj hi]
  norm_num [Four, Module.finrank_prod]

theorem finrank_planeTangent (z : Frame ℝ) : Module.finrank ℝ (PlaneTangent z) = 8 := by
  unfold PlaneTangent
  rw [Submodule.finrank_quotient, finrank_basisDirections, finrank_frameSpace]

theorem plane_class_eq {z : Frame ℝ} (v w : frameSpace z) :
    (basisDirections z).mkQ v = (basisDirections z).mkQ w ↔
      ∃ a : Four, v.val - w.val = basisRate z a := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a, congrArg Subtype.val h.symm⟩
  · rintro ⟨a,h⟩
    exact ⟨a, Subtype.ext h.symm⟩

/-- A class is represented by the speed of a smooth frame curve through the given frame. -/
theorem plane_realized {z : Frame ℝ} (u : PlaneTangent z) :
    ∃ w : frameSpace z, (basisDirections z).mkQ w = u ∧
      ∃ x : ℝ → Frame ℝ, FrameCurve x ∧ x 0 = z ∧ frameSpeed x = w.val := by
  obtain ⟨w,e⟩ := (basisDirections z).mkQ_surjective u
  exact ⟨w, e, mem_frameSpace.mp w.property⟩

def planeHeights {z : Frame ℝ} (hz : heightSq (columns z) = 0) :
    PlaneTangent z →ₗ[ℝ] E :=
  (basisDirections z).liftQ (heights.domRestrict (frameSpace z)) (by
    rintro w ⟨a,rfl⟩
    exact LinearMap.mem_ker.mpr (heights_basisRate hz a))

theorem planeHeights_mk {z : Frame ℝ} (hz : heightSq (columns z) = 0) (w : frameSpace z) :
    planeHeights hz ((basisDirections z).mkQ w) = heights w.val := rfl

theorem planeHeights_surjective {z : Frame ℝ} (hz : heightSq (columns z) = 0) :
    Function.Surjective (planeHeights hz) :=
  fun v ↦ ⟨(basisDirections z).mkQ ⟨liftHeights v, lift_in_frame hz v⟩, heights_lift v⟩

theorem planeHeights_kernel {z : Frame ℝ} (hz : heightSq (columns z) = 0) (w : frameSpace z) :
    (basisDirections z).mkQ w ∈ LinearMap.ker (planeHeights hz) ↔
      equatorVelocity z w.val := by
  rw [LinearMap.mem_ker, planeHeights_mk, heights_zero, equatorVelocity_iff hz,
    and_iff_right w.property]

theorem planeHeights_nullity {z : Frame ℝ} (hz : heightSq (columns z) = 0) :
    Module.finrank ℝ (LinearMap.ker (planeHeights hz)) = 2 := by
  have h := (planeHeights hz).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (planeHeights_surjective hz), finrank_top,
    finrank_planeTangent] at h
  have he : Module.finrank ℝ E = 6 := by norm_num [E, V6, V3, Module.finrank_prod]
  omega

end Hopf.Ambient.Deformation
