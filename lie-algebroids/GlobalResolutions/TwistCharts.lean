module

public import GlobalResolutions.TwistFamilies
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public section

/-!
# External parameter manifolds with corners

Use the extended chart at a parameter point, restricted to an open
neighborhood of its coordinate. The chart supplies unique differentials.
An ambient extension composed with the chart is a smooth representative of
the sum near the point. The coefficients are in a single family frame.
-/

open Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace GlobalResolutions.Kernel.Twist

variable {E H M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [NormedRing A] [NormedAlgebra ℝ A]
    {d k : ℕ}

/-- Local joint smooth extensions in parameter coordinates and simplex
coordinates at every point of the coefficient domain. -/
def ChartSmooth (I : ModelWithCorners ℝ E H) (f : Components (Input k) M A d) : Prop :=
  ∀ x : M, ∃ V : Set E, IsOpen V ∧ extChartAt I x x ∈ V ∧
    SmoothPositive ((extChartAt I x).target ∩ V) (reparam f (extChartAt I x).symm)

private theorem smooth_of_extension {x : M} {V : Set E} (hV : IsOpen V)
    (hx : extChartAt I x x ∈ V) {u : M → A} {v : E → A}
    (hv : ∀ y, v y = u ((extChartAt I x).symm y))
    (he : ∃ (U : Set E) (g : E → A), IsOpen U ∧ (extChartAt I x).target ∩ V ⊆ U ∧
      ContDiffOn ℝ ∞ g U ∧ EqOn v g ((extChartAt I x).target ∩ V)) :
    ContMDiffAt I 𝓘(ℝ, A) ∞ u x := by
  obtain ⟨U, g, hU, hsub, hg, ha⟩ := he
  have hxU : extChartAt I x x ∈ U := hsub ⟨mem_extChartAt_target _, hx⟩
  have hc : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I x) x := contMDiffAt_extChartAt
  apply ((hg.contDiffAt (hU.mem_nhds hxU)).contMDiffAt.comp x hc).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := I) x,
    hc.continuousAt.preimage_mem_nhds (hV.mem_nhds hx)] with y hy hyV
  change u y = g (extChartAt I x y)
  rw [← ha ⟨(extChartAt I x).map_source hy, hyV⟩, hv, (extChartAt I x).left_inv hy]

variable [FiniteDimensional ℝ E] [CompleteSpace A]

/-- Normal convergence in each parameter chart, on the entire intersection
where the coefficient hypothesis holds. -/
theorem normal_chart (m : Fin k → ℤ) (f : Components (Input k) M A d)
    (x : M) {V : Set E} (hV : IsOpen V)
    (hf : SmoothPositive ((extChartAt I x).target ∩ V) (reparam f (extChartAt I x).symm)) :
    Normal ((extChartAt I x).target ∩ V)
      (blockTerm m (reparam f (extChartAt I x).symm))
      (taylor m f ∘ (extChartAt I x).symm) :=
  (normal_taylor m _ hf ((uniqueDiffOn_extChartAt_target x).inter hV)).congr_total
    (fun y _ => taylor_reparam m f _ y)

/-- Smoothness of the entire framed Taylor sum on the parameter manifold. -/
theorem smooth_taylor (m : Fin k → ℤ) (f : Components (Input k) M A d)
    (hf : ChartSmooth I f) :
    ContMDiff I 𝓘(ℝ, A) ∞ (taylor m f) := by
  intro x
  obtain ⟨V, hV, hx, hv⟩ := hf x
  exact smooth_of_extension hV hx (taylor_reparam m f _) (extend_taylor m _ hv)

/-- The statement in arity zero includes the identity on all edges. -/
theorem smooth_object (m : Fin 0 → ℤ) (f : Components (Input 0) M A d)
    (hf : ChartSmooth I f) :
    ContMDiff I 𝓘(ℝ, A) ∞ (objectValue m f) := by
  intro x
  obtain ⟨V, hV, hx, hv⟩ := hf x
  exact smooth_of_extension hV hx (objectValue_reparam m f _) (extend_object m _ hv)

end GlobalResolutions.Kernel.Twist
