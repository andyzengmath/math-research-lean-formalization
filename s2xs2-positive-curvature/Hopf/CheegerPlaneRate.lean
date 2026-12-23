import Hopf.CheegerPlanePaths

/-!
# Tangent vectors and the kernel in a plane chart

In the normalized chart every vector in the kernel of the regular equations
is realized by a smooth plane curve. For the flat equations the realizing curve
may be kept entirely in the common-axis locus.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

open Deformation

variable {t : ℝ} {L : Probe} {z : Frame ℝ}

theorem lift_through (h : calibrates L z) {x : ℝ → Plane} (hx : PlaneCurve x)
    (he : x 0 = plane z) :
    ∃ y : ℝ → Frame ℝ, FrameCurve y ∧ (∀ s, plane (y s) = x s) ∧
      y 0 = z ∧ frameSpeed y = planeRate L x := by
  have h₀ : x 0 ∈ domain L := he.symm ▸ center_domain h
  obtain ⟨y,hy,hp,hc,hv⟩ := normalized_curve hx h₀
  exact ⟨y, hy, hp, calibrated_unique hc.self_of_nhds h
    (plane_eq_iff.mp ((hp 0).trans he)), hv⟩

theorem plane_velocities (h : calibrates L z) (w : Columns) :
    w ∈ sliceKernel L (frameSpace z) ↔
      ∃ x : ℝ → Plane, PlaneCurve x ∧ x 0 = plane z ∧ planeRate L x = w := by
  constructor
  · intro hw
    obtain ⟨y,hy,hz,hv,hc⟩ := (slice_curves h _).mpr hw
    exact ⟨_, plane_curve_of_frame hy, congrArg plane hz, (rate_of_frame hc).trans hv⟩
  · rintro ⟨x,hx,hz,rfl⟩
    obtain ⟨y,hy,_,he,hv⟩ := lift_through h hx hz
    exact ⟨mem_frameSpace.mpr ⟨y,hy,he,hv⟩, planeRate_rows hx (hz.symm ▸ center_domain h)⟩

theorem zero_velocities (h : calibrates L z) (hz : OnTorus z) (w : Columns) :
    w ∈ sliceKernel L (torusSpace z) ↔
      ∃ x : ℝ → Plane, PlaneCurve x ∧ x 0 = plane z ∧ planeRate L x = w ∧ ∀ s, Flat (x s) := by
  constructor
  · intro hw
    obtain ⟨y,hy,he,hv,hc⟩ := (flat_slice_curves h hz _).mpr hw
    exact ⟨_, plane_curve_of_frame hy, congrArg plane he,
      (rate_of_frame (fun s ↦ (hc s).1)).trans hv, fun s ↦ (flat_iff _).mpr (hc s).2⟩
  · rintro ⟨x,hx,he,rfl,hf⟩
    obtain ⟨y,hy,hp,he',hv⟩ := lift_through h hx he
    have hflat (s : ℝ) := (flat_iff (y s)).mp (by rw [hp]; exact hf s)
    exact ⟨(mem_torusSpace hz _).mpr ⟨y, hy, he', hv, hflat⟩,
      planeRate_rows hx (he.symm ▸ center_domain h)⟩

theorem curvature_second (ht : 0 < t) (h : calibrates L z) (hz : OnTorus z)
    {x : ℝ → Plane} (hx : PlaneCurve x) (he : x 0 = plane z) :
    let f := curvature t ∘ x
    let w := planeRate L x
    deriv f 0 = 0 ∧ deriv (deriv f) 0 = hessian t z w w := by
  obtain ⟨y,hy,hp,rfl,hv⟩ := lift_through h hx he
  have e : curvature t ∘ x = fun s ↦ F t (y s) := by
    funext s
    rw [Function.comp_apply, ← hp s, curvature_plane ht.le]
  dsimp only
  rw [e, ← hv]
  exact along_curve ht hy hz

/-- The Hessian is taken for twice sectional curvature, with the actual chart velocities. -/
theorem curvature_kernel (ht : 0 < t) (h : calibrates L z) (hz : OnTorus z)
    {x : ℝ → Plane} (hx : PlaneCurve x) (he : x 0 = plane z) :
    deriv (deriv (curvature t ∘ x)) 0 = 0 ↔
      ∃ y : ℝ → Plane, PlaneCurve y ∧ y 0 = x 0 ∧ planeRate L y = planeRate L x ∧
        ∀ s, Flat (y s) := by
  obtain ⟨hw,hr⟩ := (plane_velocities h _).mpr ⟨x,hx,he,rfl⟩
  rw [(curvature_second ht h hz hx he).2, he, ← zero_velocities h hz]
  exact (hessian_kernel ht hz ⟨_, hw⟩).trans (and_iff_left hr).symm

theorem curvature_transverse (ht : 0 < t) (h : calibrates L z) (hz : OnTorus z)
    {x : ℝ → Plane} (hx : PlaneCurve x) (he : x 0 = plane z) :
    0 < deriv (deriv (curvature t ∘ x)) 0 ↔ planeRate L x ∉ sliceKernel L (torusSpace z) := by
  obtain ⟨hw,hr⟩ := (plane_velocities h _).mpr ⟨x,hx,he,rfl⟩
  rw [(curvature_second ht h hz hx he).2]
  exact ⟨fun a b ↦ a.ne' ((hessian_kernel ht hz ⟨_, hw⟩).mpr b.1),
    fun a ↦ hessian_positive ht hz hw (fun b ↦ a ⟨b,hr⟩)⟩

end Hopf.Ambient.Cheeger.Parametric
