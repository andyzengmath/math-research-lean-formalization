module

public import GlobalResolutions.BarParameters
public import GlobalResolutions.TwistCharts

@[expose] public section

/-!
# Normal bar series on parameter manifolds with corners

In one family frame take all relative components, including functions,
in the same external chart. Its target supplies unique differentials
without a separate regularity assumption on the parameter domain.
-/

open Filter Set
open GlobalResolutions.Kernel.Twist
open scoped ContDiff Manifold Topology

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {E H M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [NormedRing A] [NormedAlgebra ℝ A] {p k : ℕ}

/-- The local smoothness hypothesis on the original framed forms. -/
def ChartSmooth (I : ModelWithCorners ℝ E H) (f : Input k → Forms M A p) : Prop :=
  ∀ x : M, ∃ V : Set E, IsOpen V ∧ extChartAt I x x ∈ V ∧
    ∀ i, SmoothForms ((extChartAt I x).target ∩ V) (family f (extChartAt I x).symm i)

theorem Extends.contMDiffAt {x : M} {V : Set E} {u : M → A}
    (h : Extends ((extChartAt I x).target ∩ V) (u ∘ (extChartAt I x).symm))
    (hV : IsOpen V) (hx : extChartAt I x x ∈ V) :
    ContMDiffAt I 𝓘(ℝ, A) ∞ u x := by
  obtain ⟨U, g, hU, hsub, hg, he⟩ := h
  have hxU : extChartAt I x x ∈ U := hsub ⟨mem_extChartAt_target _, hx⟩
  have hc : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I x) x := contMDiffAt_extChartAt
  apply ((hg.contDiffAt (hU.mem_nhds hxU)).contMDiffAt.comp x hc).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := I) x,
    hc.continuousAt.preimage_mem_nhds (hV.mem_nhds hx)] with y hy hyV
  change u y = g (extChartAt I x y)
  rw [← he ⟨(extChartAt I x).map_source hy, hyV⟩, Function.comp_apply, (extChartAt I x).left_inv hy]

variable [FiniteDimensional ℝ E] [CompleteSpace A]
    (m : Fin k → ℤ) (f : Input k → Forms M A p)

/-- The same compact-uniform estimate for the original series and for
the two sides of its bar equation. The disjoint terms and the terms
grouped by homogeneous word admit arbitrary finite partial sums. -/
theorem normal_bar_chart (x : M) {V : Set E} (hV : IsOpen V)
    (hf : ∀ i, SmoothForms ((extChartAt I x).target ∩ V) (family f (extChartAt I x).symm i)) :
    let P := (extChartAt I x).target ∩ V
    let g := (extChartAt I x).symm
    let F := family f g
    Normal P (expanded m F) (series m f ∘ g) ∧
    Normal P (inputTerm m F) (inputSum m f ∘ g) ∧
    Normal P (outputTerm m F) (outputSum m f ∘ g) ∧
    Normal P (inputWord m F) (inputSum m f ∘ g) ∧
    Normal P (outputWord m F) (outputSum m f ∘ g) := by
  have hP := (uniqueDiffOn_extChartAt_target (I := I) x).inter hV
  exact ⟨(normal_expanded m _ hf hP).congr_total (fun y _ => series_family m f _ y),
    (normal_inputTerm m _ hf hP).congr_total (fun y _ => inputSum_family m f _ y),
    (normal_outputTerm m _ hf hP).congr_total (fun y _ => outputSum_family m f _ y),
    (normal_inputWord m _ hf hP).congr_total (fun y _ => inputSum_family m f _ y),
    (normal_outputWord m _ hf hP).congr_total (fun y _ => outputSum_family m f _ y)⟩

/-- Both sides and the original word series are smooth in the external
parameters in every dimension, including evaluation at vertices. -/
theorem smooth_bar (hf : ChartSmooth I f) :
    ContMDiff I 𝓘(ℝ, A) ∞ (series m f) ∧ ContMDiff I 𝓘(ℝ, A) ∞ (inputSum m f) ∧
    ContMDiff I 𝓘(ℝ, A) ∞ (outputSum m f) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · obtain ⟨V, hV, hx, hs⟩ := hf x
    refine Extends.contMDiffAt ?_ hV hx
    exact (extends_series m _ hs).congr fun y _ => series_family m f _ y
  · obtain ⟨V, hV, hx, hs⟩ := hf x
    refine Extends.contMDiffAt ?_ hV hx
    exact (extends_inputSum m _ hs).congr fun y _ => inputSum_family m f _ y
  · obtain ⟨V, hV, hx, hs⟩ := hf x
    refine Extends.contMDiffAt ?_ hV hx
    exact (extends_outputSum m _ hs).congr fun y _ => outputSum_family m f _ y

end GlobalResolutions.Kernel.Bar
