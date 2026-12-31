module

public import GlobalResolutions.FamilyLocalFrame
public import GlobalResolutions.GlobalCoordinates

@[expose] public section

/-!
# Common chart neighborhoods for smooth fiber forms

A finite splitting reduces simultaneous smoothness for all dual labels
to a single smooth field in a chart. The parameter neighborhood works
over the entire closed simplex.
-/

open Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped TensorProduct ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M] {J : ModelWithCorners ℝ D K}
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {p : ℕ} {σ : M → ↥(ordered p) → N}
    (h : ChartJoint J I σ)
    {G : Type*} [AddCommGroup G] [Module C^∞⟮I, N; ℝ⟯ G]
    [Module.Finite C^∞⟮I, N; ℝ⟯ G] [Module.Projective C^∞⟮I, N; ℝ⟯ G] {k : ℕ}

include h in
theorem smoothIn_iff_common_chart (b : Along I σ G k) :
    FiberForm.SmoothIn J b ↔
      ∀ x : M, ∃ V : Set D, IsOpen V ∧ extChartAt J x x ∈ V ∧
        let τ := fun y : ↥((extChartAt J x).target ∩ V) => σ ((extChartAt J x).symm y.val)
        Joint I τ ∧ FiberForm.SmoothOn
          (χ := fun y t => fiberPoint I (τ y t)) (fun y => b ((extChartAt J x).symm y.val)) := by
  constructor
  · intro hb x
    obtain ⟨n, r, i, _, _, hi⟩ :=
      Module.Finite.exists_comp_eq_id_of_projective C^∞⟮I, N; ℝ⟯ G
    obtain ⟨V, ho, hx, hs⟩ := ((smoothIn_iff_coordinates h hi b).mp hb).chart x
    obtain ⟨U, hu, hy, ht⟩ := h x
    have sub : (extChartAt J x).target ∩ (U ∩ V) ⊆ (extChartAt J x).target ∩ U :=
      inter_subset_inter_right _ inter_subset_left
    have sub' : (extChartAt J x).target ∩ (U ∩ V) ⊆ (extChartAt J x).target ∩ V :=
      inter_subset_inter_right _ inter_subset_right
    have hτ := ht.change (SmoothParameter.restrict sub)
    refine ⟨U ∩ V, hu.inter ho, ⟨hy, hx⟩, hτ, (smoothOn_iff_coordinates hτ hi _).mpr ?_⟩
    obtain ⟨H, hH, he⟩ := hs
    refine ⟨_, hH.change (SmoothParameter.restrict sub'), fun y t v => ?_⟩
    exact he ⟨y.val, sub' y.property⟩ t v
  · intro hc
    refine FiberForm.smoothIn_of_chart J b fun x => ?_
    obtain ⟨V, ho, hx, _, hs⟩ := hc x
    exact ⟨V, ho, hx, hs⟩

end GlobalResolutions.Kernel.CE
