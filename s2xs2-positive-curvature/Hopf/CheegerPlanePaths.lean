import Hopf.CheegerAtlas
import Hopf.CheegerSliceCurves

/-!
# Curves and Hessians in normalized plane coordinates

Smooth plane paths lift through any chart containing their initial plane.
Differentiating the chart representative keeps the four normalization rows fixed.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

open Deformation

/-- Smooth at the marked point in a plane chart. -/
def PlaneCurve (x : ℝ → Plane) : Prop :=
  ContinuousAt x 0 ∧ ∃ L, x 0 ∈ domain L ∧ ContDiffAt ℝ ∞ (coordinates L ∘ x) 0

variable {L : Probe} {x : ℝ → Plane}

theorem plane_curve_of_frame {y : ℝ → Frame ℝ} (hy : FrameCurve y) :
    PlaneCurve (fun s ↦ plane (y s)) := by
  have h : ContinuousAt y 0 :=
    (show Topology.IsInducing columns from ⟨rfl⟩).continuousAt_iff.mpr
      ((columns_smooth_iff y).mpr hy).continuousAt
  have cp := plane_continuous.continuousAt.comp h
  obtain ⟨L,hL⟩ := exists_probe (y 0)
  have hd := center_domain hL
  refine ⟨cp, L, hd, ?_⟩
  have e : coordinates L ∘ (fun s ↦ plane (y s)) =ᶠ[𝓝 (0 : ℝ)]
      normalize L ∘ (fun s ↦ columns (y s)) := by
    filter_upwards [cp.eventually ((domain_open L).eventually_mem hd)] with s hs
    exact coordinates_frame hs
  exact ((normalize_smooth ((plane_domain _ _).mp hd)).comp 0
    ((columns_smooth_iff y).mpr hy)).congr_of_eventuallyEq e

theorem PlaneCurve.in_chart (hx : PlaneCurve x) (h : x 0 ∈ domain L) :
    ContDiffAt ℝ ∞ (coordinates L ∘ x) 0 := by
  obtain ⟨hc,M,hM,hs⟩ := hx
  have e : coordinates L ∘ x =ᶠ[𝓝 (0 : ℝ)] normalize L ∘ (coordinates M ∘ x) := by
    filter_upwards [hc.eventually ((domain_open L).eventually_mem h),
      hc.eventually ((domain_open M).eventually_mem hM)] with s ht hk
    exact (transition hk ht).2.1.symm
  exact ((transition hM h).2.2.comp 0 hs).congr_of_eventuallyEq e

theorem normalized_curve (hx : PlaneCurve x) (h : x 0 ∈ domain L) :
    ∃ y : ℝ → Frame ℝ, FrameCurve y ∧ (∀ s, plane (y s) = x s) ∧
      (∀ᶠ s in 𝓝 0, calibrates L (y s)) ∧ frameSpeed y = deriv (coordinates L ∘ x) 0 := by
  classical
  let y := fun s ↦ if e : x s ∈ domain L then inSlice (coordinates_mem e)
    else representative (x s)
  have hc : ∀ᶠ s in 𝓝 (0 : ℝ), calibrates L (y s) := by
    filter_upwards [hx.1.eventually ((domain_open L).eventually_mem h)] with s hs
    dsimp only [y]
    rw [dite_eq_left hs]
    exact (mem_slice _ _).mp (coordinates_mem hs)
  have hp (s : ℝ) : plane (y s) = x s := by
    dsimp only [y]
    split_ifs with hs
    · exact coordinates_recover hs
    · exact plane_rep _
  have e : (fun s ↦ columns (y s)) =ᶠ[𝓝 (0 : ℝ)] coordinates L ∘ x := by
    filter_upwards [hc] with s hs
    rw [Function.comp_apply, ← hp s, coordinates_center hs]
  exact ⟨y, (columns_smooth_iff _).mp ((hx.in_chart h).congr_of_eventuallyEq e),
    hp, hc, e.deriv_eq⟩

theorem plane_curve_iff : PlaneCurve x ↔
    ∃ y : ℝ → Frame ℝ, FrameCurve y ∧ ∀ s, plane (y s) = x s := by
  constructor
  · intro hx
    obtain ⟨L,h⟩ := domain_cover (x 0)
    obtain ⟨y,hy,hp,_⟩ := normalized_curve hx h
    exact ⟨y,hy,hp⟩
  · rintro ⟨y,hy,e⟩
    rw [← funext e]
    exact plane_curve_of_frame hy

def planeRate (L : Probe) (x : ℝ → Plane) : Columns := deriv (coordinates L ∘ x) 0

theorem planeRate_rows (hx : PlaneCurve x) (h : x 0 ∈ domain L) : rows L (planeRate L x) = 0 := by
  have he : rows L ∘ (coordinates L ∘ x) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1,0,0,1) := by
    filter_upwards [hx.1.eventually ((domain_open L).eventually_mem h)] with s hs
    exact (coordinates_mem hs).2
  have hd := (rows L).hasFDerivAt.comp_hasDerivAt 0
    ((hx.in_chart h).differentiableAt (by simp)).hasDerivAt
  rw [planeRate, ← hd.deriv, he.deriv_eq, deriv_const]

theorem rate_of_frame {y : ℝ → Frame ℝ} (hc : ∀ s, calibrates L (y s)) :
    planeRate L (fun s ↦ plane (y s)) = frameSpeed y := by
  have he : coordinates L ∘ (fun s ↦ plane (y s)) = fun s ↦ columns (y s) :=
    funext fun s ↦ coordinates_center (hc s)
  rw [planeRate, he]
  rfl

end Hopf.Ambient.Cheeger.Parametric
