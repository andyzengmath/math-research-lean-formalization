import Hopf.ProfileScreen
import Hopf.ProfileJet

/-!
# Four-dimensional complements of the flat frame velocities
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {z : Anchor} {hz : z ∈ anchors} {L : V →L[ℝ] Columns}

/-- A transverse lift through the specified angular frame. -/
structure Transverse {z : Anchor} (hz : z ∈ anchors) (L : V →L[ℝ] Columns) : Prop where
  tangent : ∀ v, L v ∈ frameSpace (center z hz)
  inject : ∀ v, L v ∈ torusSpace (center z hz) → v = 0
  cover : ∀ w ∈ frameSpace (center z hz), ∃ v, w - L v ∈ torusSpace (center z hz)

theorem normal_transverse (hz : z ∈ anchors) : Transverse hz (normalLift z) :=
  ⟨normalLift_mem hz, fun _ h ↦ lift_transverse hz h, fun _ hw ↦ ⟨_,lift_covers hz hw⟩⟩

theorem transverse_of_rank [FiniteDimensional ℝ V] (hz : z ∈ anchors)
    (rank : Module.finrank ℝ V = 4)
    (tang : ∀ v, L v ∈ frameSpace (center z hz))
    (inj : ∀ v, L v ∈ torusSpace (center z hz) → v = 0) :
    Transverse hz L := by
  let T := ((ContinuousLinearMap.snd ℝ E Four).comp ((screenRate z).comp L)).toLinearMap
  have hi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    apply inj
    rw [← screen_kernel hz, LinearMap.mem_ker]
    exact Prod.ext ((screen_fst hz _).mpr (tang v)) hv
  have dim : Module.finrank ℝ V = Module.finrank ℝ Four := by
    norm_num [rank, Four, Module.finrank_prod]
  have onto : Function.Surjective T := (LinearEquiv.ofInjectiveOfFinrankEq T hi dim).surjective
  refine ⟨tang,inj,?_⟩
  intro w hw
  obtain ⟨v,hv⟩ := onto (screenRate z w).2
  refine ⟨v,?_⟩
  rw [← screen_kernel hz, LinearMap.mem_ker]
  change screenRate z (w - L v) = 0
  rw [map_sub,sub_eq_zero]
  exact Prod.ext (((screen_fst hz _).mpr hw).trans ((screen_fst hz _).mpr (tang v)).symm) hv.symm

theorem Transverse.positive (h : Transverse hz L) {v : V} (hv : v ≠ 0) :
    0 < backgroundHess (origin z) 0 (L v) (L v) :=
  hessian_pos (center_flat hz) (h.tangent v) (fun ht ↦ hv (h.inject v ht))

theorem Transverse.values (h : Transverse hz L) {w : Columns}
    (hw : w ∈ frameSpace (center z hz)) :
    ∃ v, planeJet z w = planeJet z (L v) := by
  obtain ⟨v,hv⟩ := h.cover w hw
  exact ⟨v,jet_eq hz hv⟩

end Hopf.Ambient.Reduction
