import Hopf.CheegerTangentChart
import Hopf.LimitChange

/-!
# Homotheties in stereographic charts

The chart conditions only evaluate the maps on the unit sphere product.
Radial retraction gives ambient representatives smooth at each point of the product.
-/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

/-- Smoothness in each source chart, with values in the ambient vector space. -/
def ChartMap (f : E → E) : Prop :=
  ∀ p, unitSphereProduct p → ∀ B : TangentBasis p, ContDiffAt ℝ ∞ (f ∘ localPoint B) 0

/-- Pullback by the chart differential, with a common multiplier at all points. -/
def ChartPull (G H : E → Form) (c : ℝ) (f : E → E) : Prop :=
  ∀ p, unitSphereProduct p → ∀ B : TangentBasis p, ∀ u v : Normal.Space,
    H (f p) (fderiv ℝ (f ∘ localPoint B) 0 u) (fderiv ℝ (f ∘ localPoint B) 0 v) =
      c * G p (B.embed u) (B.embed v)

variable {f g : E → E} {G H : E → Form} {c : ℝ} {p : E}

private theorem chart_roundtrip_near {X : Type*} {l : Filter X} {k : X → E}
    (B : TangentBasis p) (hp : unitSphereProduct p) (hk : Tendsto k l (𝓝 p))
    (hu : ∀ᶠ x in l, unitSphereProduct (k x)) :
    k =ᶠ[l] localPoint B ∘ localCoordinates B ∘ k := by
  have hpatch : chartPatch p p := by simpa using localPoint_mem_patch B hp 0
  filter_upwards [hu, hk.eventually ((isOpen_chartPatch p).mem_nhds hpatch)] with x hx hy
  exact (localPoint_localCoordinates B hp hx hy).symm

/-- Smoothness in both source and target coordinates characterizes a smooth sphere map. -/
theorem chartMap_iff_coordinates (hm : ∀ p, unitSphereProduct p → unitSphereProduct (f p)) :
    ChartMap f ↔ ∀ p, unitSphereProduct p → ∀ B : TangentBasis p,
      ContinuousAt (f ∘ localPoint B) 0 ∧ ∀ C : TangentBasis (f p),
        ContDiffAt ℝ ∞ (localCoordinates C ∘ f ∘ localPoint B) 0 := by
  constructor
  · intro hf p hp B
    refine ⟨(hf p hp B).continuousAt, fun C ↦ ?_⟩
    have hpatch : chartPatch (f p) ((f ∘ localPoint B) 0) := by
      simpa using localPoint_mem_patch C (hm p hp) 0
    exact (smooth_localCoordinates C hpatch).comp 0 (hf p hp B)
  · intro h p hp B
    obtain ⟨C⟩ := tangent_basis (hm p hp)
    obtain ⟨hc, hs⟩ := h p hp B
    have ht : Tendsto (f ∘ localPoint B) (𝓝 0) (𝓝 (f p)) := by
      simpa using hc.tendsto
    exact ((smooth_localPoint C).contDiffAt.comp 0 (hs C)).congr_of_eventuallyEq
      (chart_roundtrip_near C (hm p hp) ht
        (Eventually.of_forall fun z ↦ hm _ (localPoint_unit B hp z)))

/-- Radial extension of a map smooth in source coordinates. -/
theorem ChartMap.smooth_retract (hf : ChartMap f) (hp : unitSphereProduct p) :
    ContDiffAt ℝ ∞ (f ∘ retract) p := by
  obtain ⟨B⟩ := tangent_basis hp
  have hr := retract_smooth hp
  have ht : Tendsto retract (𝓝 p) (𝓝 p) := by
    simpa only [retract_fixed hp] using hr.continuousAt.tendsto
  have hpatch : chartPatch p (retract p) := by
    simpa only [localPoint_zero, retract_fixed hp] using localPoint_mem_patch B hp 0
  have hc := (smooth_localCoordinates B hpatch).comp p hr
  have hs : ContDiffAt ℝ ∞ (f ∘ localPoint B) ((localCoordinates B ∘ retract) p) := by
    simpa only [Function.comp_apply, retract_fixed hp, localCoordinates_center B hp] using hf p hp B
  apply (hs.comp p hc).congr_of_eventuallyEq
  exact (chart_roundtrip_near B hp ht (retract_unit hp)).mono fun x hx ↦ congrArg f hx

private theorem chart_differential (B : TangentBasis p) (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (f ∘ localPoint B) 0 = (fderiv ℝ f p).comp B.embed := by
  have h : DifferentiableAt ℝ f (localPoint B 0) := by simpa using hf
  rw [fderiv_comp 0 h ((smooth_localPoint B).differentiable (by simp) 0),
    localPoint_fderiv_zero, localPoint_zero]

theorem Change.chartMap (h : Change f g) : ChartMap f := by
  intro p hp B
  apply ContDiffAt.comp 0 _ (smooth_localPoint B).contDiffAt
  simpa using h.smooth p hp

theorem ChartPull.pulls_retract (h : ChartPull G H c f) (hf : ChartMap f) :
    Pulls G H c (f ∘ retract) := by
  intro p hp u v hu hv
  obtain ⟨B⟩ := tangent_basis hp
  have he : (f ∘ retract) ∘ localPoint B = f ∘ localPoint B :=
    funext fun z ↦ congrArg f (retract_fixed (localPoint_unit B hp z))
  have hd := chart_differential B ((hf.smooth_retract hp).differentiableAt (by simp))
  rw [he] at hd
  simpa only [hd, ContinuousLinearMap.comp_apply, B.right hu, B.right hv,
    Function.comp_apply, retract_fixed hp] using h p hp B (B.recover u) (B.recover v)

/-- Homotheties are exactly the inverse pairs smooth in charts with a positive pullback scale. -/
theorem homothetic_iff_chart (G H : E → Form) :
    Homothetic G H ↔ ∃ (f g : E → E) (c : ℝ),
      MapPair f g ∧ ChartMap f ∧ ChartMap g ∧ 0 < c ∧ ChartPull G H c f := by
  constructor
  · rintro ⟨f, g, c, h, hc, e⟩
    refine ⟨f, g, c, h.maps, h.chartMap, h.swap.chartMap, hc, ?_⟩
    intro p hp B u v
    rw [chart_differential B (h.differential hp).differentiableAt]
    exact e p hp _ _ (B.tangent u) (B.tangent v)
  · rintro ⟨f, g, c, h, hf, hg, hc, e⟩
    exact ⟨f ∘ retract, g ∘ retract, c,
      ⟨h.extended, fun _ hp ↦ hf.smooth_retract hp, fun _ hp ↦ hg.smooth_retract hp⟩,
      hc, e.pulls_retract hf⟩

end Hopf.Ambient.Cheeger.Parametric.Comparison
