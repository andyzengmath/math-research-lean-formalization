import Hopf.SurfaceFactors
import Hopf.NormalGraph

/-!
# The two tangent directions among the six latitude coordinates
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface

open Cheeger Deformation
open Normal (Motion jet)

/-- Group the six coordinates by sphere instead of by value and derivative. -/
def heightsMap : Motion ≃ₗᵢ[ℝ] E where
  toFun v := ((v.1.1, v.2.1.1, v.2.2.1), (v.1.2, v.2.1.2, v.2.2.2))
  invFun w := ((w.1.1, w.2.1), (w.1.2.1, w.2.2.1), (w.1.2.2, w.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    change ‖(((v.1.1, v.2.1.1, v.2.2.1), (v.1.2, v.2.1.2, v.2.2.2)) : E)‖ = ‖v‖
    simp only [Prod.norm_def]
    ac_rfl

theorem heights_jet (f : Param → Param) (x : Param) :
    heightsMap (jet f x) = liftData f x := rfl

theorem heights_rotation (k : AngleRotation) (x : Param) :
    heightsMap (jet (rotationField k) x) ∈ tiltHeights (angularFrame x) := by
  have h := angular_tilts _ (belt_unit x) (zs_belt x) (zt_belt x)
  rw [heights_jet, rotation_liftData]
  cases k
  · exact (tiltHeights (angularFrame x)).neg_mem h.1
  · exact (tiltHeights (angularFrame x)).neg_mem h.2

theorem rotation_norm (k : AngleRotation) (x : Param) :
    ‖jet (rotationField k) x‖ ≤ 1 := by
  rw [← heightsMap.norm_map, heights_jet, rotation_liftData, norm_neg]
  cases k <;> simp [tiltA, tiltB, belt, Prod.norm_def, Real.abs_sin_le_one, Real.abs_cos_le_one]

theorem heights_tilts (x w : Param) :
    heightsMap (w.1 • jet (rotationField .first) x + w.2 • jet (rotationField .second) x) =
      -(tiltPair (belt x) w) := by
  simp [map_add, map_smul, heights_jet, rotation_liftData, tiltPair, add_comm]

attribute [local irreducible] tiltHeights heightSq columns

/-- The plane motions coming from rotation of the common axis span the entire
tilt subspace even when the two base points are parallel or antiparallel. -/
theorem rotation_span (x : Param) (v : Motion) :
    heightsMap v ∈ tiltHeights (angularFrame x) ↔
      ∃ w : Param,
        w.1 • jet (rotationField .first) x + w.2 • jet (rotationField .second) x = v := by
  have h := angular_tilts _ (belt_unit x) (zs_belt x) (zt_belt x)
  have hz := angular_height _ (belt_unit x) (zs_belt x) (zt_belt x)
  have hs : LinearMap.range (tiltPair (belt x)) = tiltHeights (angularFrame x) :=
    tilt_span (z := angularFrame x) hz h.1 h.2
  rw [← hs, LinearMap.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨-w, heightsMap.injective ?_⟩
    rw [heights_tilts, map_neg, neg_neg, hw]
  · rintro ⟨w, rfl⟩
    exact ⟨-w, by rw [map_neg, heights_tilts]⟩

theorem rotations_independent (x : Param) :
    Function.Injective (fun w : Param ↦
      w.1 • jet (rotationField .first) x + w.2 • jet (rotationField .second) x) := by
  intro a b he
  have h := congrArg heightsMap he
  rw [heights_tilts, heights_tilts, neg_inj] at h
  exact tiltPair_injective (belt_unit x) (zs_belt x) h

end Hopf.Ambient.Latitude
