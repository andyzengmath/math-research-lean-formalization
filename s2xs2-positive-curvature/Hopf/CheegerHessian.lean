import Hopf.CheegerQuotient
import Hopf.CheegerRank
import Hopf.RegularLevel

/-!
# The zero set and the Hessian in frame and plane coordinates

The velocity spaces use actual curves. Plane velocities are classes modulo changes
of the two generators. The frame level equations have ten independent components
in the eighteen ambient coordinates, including at both collinear loci.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

open Deformation

variable {t : ℝ}

theorem flat_level (ht : 0 < t) {z : Frame ℝ} (hz : OnTorus z) :
    ∃ G : Columns → E × Four,
      (∀ᶠ q in 𝓝 (columns z), ContDiffAt ℝ ∞ G q ∧
        (G q = 0 ↔ ∃ x : Frame ℝ, columns x = q ∧ F t x = 0)) ∧
      Function.Surjective (fderiv ℝ G (columns z)) ∧
      LinearMap.ker (fderiv ℝ G (columns z)).toLinearMap = torusSpace z := by
  obtain ⟨G, h, hs, hk⟩ := regular_level ((background_zero_iff_torus z).mpr hz)
  refine ⟨G, ?_, hs, hk⟩
  filter_upwards [h] with q e
  simpa only [curvature_zero_iff ht, background_zero_iff_torus] using e

/-- The quotient by the four changes of basis has dimension eight. -/
def FlatHessian (t : ℝ) (z : Frame ℝ) (B : LinearMap.BilinForm ℝ (PlaneTangent z)) : Prop :=
  (∀ u v : frameSpace z,
    B ((basisDirections z).mkQ u) ((basisDirections z).mkQ v) = hessian t z u.val v.val) ∧
  (∀ u v, B u v = B v u) ∧
  (∀ u : frameSpace z, (basisDirections z).mkQ u ∈ LinearMap.ker B ↔ torusVelocity z u.val) ∧
  (∀ u, 0 < B u u ↔ u ∉ LinearMap.ker B) ∧
  Module.finrank ℝ (LinearMap.ker B) = 4 ∧ Module.finrank ℝ (LinearMap.range B) = 4

theorem plane_hessian (ht : 0 < t) {z : Frame ℝ} (hz : OnTorus z) :
    ∃ B, FlatHessian t z B :=
  exists_plane_form hz (hessian t z) (hessian_symmetric ht.le z) (hessian_nonneg ht hz)
    (hessian_kernel ht hz)

theorem plane_second (ht : 0 < t) {x : ℝ → Frame ℝ} (hx : FrameCurve x) (hz : OnTorus (x 0))
    {B : LinearMap.BilinForm ℝ (PlaneTangent (x 0))} (hb : FlatHessian t (x 0) B) :
    deriv (deriv (fun s ↦ F t (x s))) 0 = B (planeSpeed hx) (planeSpeed hx) := by
  rw [(along_curve ht hx hz).2]
  let w : frameSpace (x 0) := ⟨frameSpeed x, mem_frameSpace.mpr ⟨x, hx, rfl, rfl⟩⟩
  exact (hb.1 w w).symm

theorem plane_second_invariant (ht : 0 < t) {x y : ℝ → Frame ℝ}
    (h : ∀ᶠ s in 𝓝 0, SamePlane (x s) (y s)) :
    deriv (deriv (fun s ↦ F t (x s))) 0 = deriv (deriv (fun s ↦ F t (y s))) 0 :=
  (show (fun s ↦ F t (x s)) =ᶠ[𝓝 0] fun s ↦ F t (y s) from
    h.mono fun _ hs ↦ same_plane ht.le hs).deriv.deriv_eq

end Hopf.Ambient.Cheeger.Parametric
