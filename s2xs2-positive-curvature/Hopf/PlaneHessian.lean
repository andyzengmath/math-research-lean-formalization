import Hopf.PlaneTangent
import Hopf.NormalHessian

/-!
# The Hessian on the eight-dimensional quotient of frame velocities

Pulling back the positive form on the six height coordinates gives
the Hessian on plane velocities. Its radical consists exactly of
velocities in the zero set. Two moving representatives of a plane
give the same second variation, including across an orientation reversal.
-/

noncomputable section
open Filter
open scoped Topology
namespace Hopf.Ambient.Deformation
open Cheeger

attribute [local irreducible] normalForm sectionHessian heightSq heights planeHeights

def planeHessian (t : ℝ) {z : Frame ℝ} (hz : heightSq (columns z) = 0) :
    LinearMap.BilinForm ℝ (PlaneTangent z) := by
  refine LinearMap.mk₂ ℝ (fun u v ↦ normalForm t z (planeHeights hz u) (planeHeights hz v))
    ?_ ?_ ?_ ?_
  all_goals intros; simp only [map_add, map_smul, add_apply, smul_apply]

theorem planeHessian_apply (t : ℝ) {z : Frame ℝ} (hz : heightSq (columns z) = 0)
    (u v : PlaneTangent z) :
    planeHessian t hz u v = normalForm t z (planeHeights hz u) (planeHeights hz v) := rfl

theorem planeHessian_mk {t : ℝ} {z : Frame ℝ} (hz : heightSq (columns z) = 0)
    (h : NormalHessian t z) (u v : frameSpace z) :
    planeHessian t hz ((basisDirections z).mkQ u) ((basisDirections z).mkQ v) =
      sectionHessian t z u.val v.val := by
  rw [planeHessian_apply, planeHeights_mk, planeHeights_mk, h.2.2.1]

theorem planeHessian_kernel {t : ℝ} {z : Frame ℝ} (hz : heightSq (columns z) = 0)
    (h : NormalHessian t z) :
    LinearMap.ker (planeHessian t hz) = LinearMap.ker (planeHeights hz) := by
  ext u
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro e
    by_contra ne
    have hp := h.2.1 _ ne
    rw [← planeHessian_apply, e, LinearMap.zero_apply] at hp
    exact lt_irrefl _ hp
  · intro e
    apply LinearMap.ext
    intro v
    rw [planeHessian_apply, e, map_zero]
    rfl

def PlaneHessian (t : ℝ) {z : Frame ℝ} (hz : heightSq (columns z) = 0) : Prop :=
  Module.finrank ℝ (basisDirections z) = 4 ∧ Module.finrank ℝ (PlaneTangent z) = 8 ∧
  Function.Surjective (planeHeights hz) ∧
  Module.finrank ℝ (LinearMap.range (planeHessian t hz)) = 6 ∧
  Module.finrank ℝ (LinearMap.ker (planeHessian t hz)) = 2 ∧
  (∀ u v, planeHessian t hz u v = planeHessian t hz v u) ∧
  (∀ u v : frameSpace z,
    planeHessian t hz ((basisDirections z).mkQ u) ((basisDirections z).mkQ v) =
      sectionHessian t z u.val v.val) ∧
  (∀ w : frameSpace z, (basisDirections z).mkQ w ∈ LinearMap.ker (planeHessian t hz) ↔
    equatorVelocity z w.val) ∧
  ∀ u, 0 < planeHessian t hz u u ↔ u ∉ LinearMap.ker (planeHessian t hz)

theorem plane_hessian {t : ℝ} {z : Frame ℝ} (hz : heightSq (columns z) = 0)
    (h : NormalHessian t z) : PlaneHessian t hz := by
  have hk := planeHessian_kernel hz h
  have dim : Module.finrank ℝ (LinearMap.ker (planeHessian t hz)) = 2 := by
    rw [hk, planeHeights_nullity]
  have rank := (planeHessian t hz).finrank_range_add_finrank_ker
  rw [dim, finrank_planeTangent] at rank
  refine ⟨finrank_basisDirections z, finrank_planeTangent z, planeHeights_surjective hz,
    by omega, dim, fun u v ↦ h.1 _ _, planeHessian_mk hz h, ?_, ?_⟩
  · rw [hk]
    exact planeHeights_kernel hz
  · intro u
    rw [hk, LinearMap.mem_ker, planeHessian_apply]
    refine ⟨fun hp e ↦ ?_, h.2.1 _⟩
    rw [e, map_zero] at hp
    exact lt_irrefl _ hp

/-- Moving representatives may also have different ordered bases at the center. -/
def SamePlane (x y : Frame ℝ) : Prop :=
  x.p = y.p ∧ ∃ a b c d : ℝ, a*d - b*c ≠ 0 ∧
    x.u = a • y.u + b • y.v ∧ x.v = c • y.u + d • y.v

def planeSpeed {x : ℝ → Frame ℝ} (hx : FrameCurve x) : PlaneTangent (x 0) :=
  (basisDirections (x 0)).mkQ ⟨frameSpeed x, mem_frameSpace.mpr ⟨x,hx,rfl,rfl⟩⟩

theorem plane_second {t : ℝ} (ht : Admissible t 0) (hn : ∀ z : Frame ℝ, 0 ≤ sec t 0 z)
    {x : ℝ → Frame ℝ} (hx : FrameCurve x) (hz : heightSq (columns (x 0)) = 0) :
    deriv (deriv (fun s ↦ sec t 0 (x s))) 0 =
      planeHessian t hz (planeSpeed hx) (planeSpeed hx) := by
  rw [(second_normal ht hn hx hz).2, planeHessian_apply, planeSpeed, planeHeights_mk]

theorem plane_second_basis {t : ℝ} (ht : Admissible t 0)
    (hn : ∀ z : Frame ℝ, 0 ≤ sec t 0 z) {x y : ℝ → Frame ℝ}
    (hx : FrameCurve x) (hy : FrameCurve y) (hz : heightSq (columns (x 0)) = 0)
    (hw : heightSq (columns (y 0)) = 0) (he : ∀ᶠ s in 𝓝 (0 : ℝ), SamePlane (x s) (y s)) :
    planeHessian t hz (planeSpeed hx) (planeSpeed hx) =
      planeHessian t hw (planeSpeed hy) (planeSpeed hy) := by
  have e : (fun s ↦ sec t 0 (x s)) =ᶠ[𝓝 0] (fun s ↦ sec t 0 (y s)) := by
    filter_upwards [he] with s h
    obtain ⟨p,a,b,c,d,ne,u,v⟩ := h
    unfold sec
    rw [p,u,v,sectionValue_basis t 0 (y s).hp _ _ _ _ _ _ ne]
  rw [← plane_second ht hn hx hz, ← plane_second ht hn hy hw]
  exact e.deriv.deriv_eq

end Hopf.Ambient.Deformation
