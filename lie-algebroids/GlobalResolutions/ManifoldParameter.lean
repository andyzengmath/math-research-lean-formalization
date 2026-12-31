module

public import GlobalResolutions.BarCharts
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions

@[expose] public section

/-!
# Smooth maps of the parameter manifolds

At a parameter corner the coordinate expression must extend smoothly
on a neighborhood of the chart center. To compose two extensions it
suffices to shrink the source neighborhood once.
-/

open Filter Set
open scoped ContDiff Manifold

namespace GlobalResolutions.Kernel.Bar

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H}
    {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} {φ : N → M}
    {G L T : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace L] [TopologicalSpace T] [ChartedSpace L T]
    {D : ModelWithCorners ℝ G L} {ψ : T → N}

structure ManifoldParameter (J : ModelWithCorners ℝ F K) (I : ModelWithCorners ℝ E H)
    (φ : N → M) : Prop where
  continuous : Continuous φ
  smooth : ∀ y, ∃ (W : Set F) (g : F → E), IsOpen W ∧ extChartAt J y y ∈ W ∧
    ContDiffOn ℝ ∞ g W ∧ EqOn (writtenInExtChartAt J I y φ) g ((extChartAt J y).target ∩ W)

namespace ManifoldParameter

theorem id (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] : ManifoldParameter I I (@_root_.id M) := by
  refine ⟨continuous_id, fun x =>
    ⟨univ, _root_.id, isOpen_univ, mem_univ _, contDiffOn_id, ?_⟩⟩
  exact fun _ h => (extChartAt I x).right_inv h.1

theorem comp (hφ : ManifoldParameter J I φ) (hψ : ManifoldParameter D J ψ) :
    ManifoldParameter D I (φ ∘ ψ) := by
  refine ⟨hφ.continuous.comp hψ.continuous, ?_⟩
  intro z
  obtain ⟨V, f, hV, hy, hf, ef⟩ := hφ.smooth (ψ z)
  obtain ⟨W, g, hW, hz, hg, eg⟩ := hψ.smooth z
  have hc := (continuousAt_extChartAt_symm (I := D) z).tendsto
  rw [extChartAt_to_inv z] at hc
  obtain ⟨B, hB, ho, hm⟩ := mem_nhds_iff.mp
    ((hψ.continuous.continuousAt.tendsto.comp hc)
      (extChartAt_source_mem_nhds (I := J) (ψ z)))
  have hgz : g (extChartAt D z z) ∈ V := by
    rw [← eg ⟨mem_extChartAt_target z, hz⟩,
      writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source z)]
    exact hy
  refine ⟨B ∩ (W ∩ g ⁻¹' V), f ∘ g, ho.inter (hg.continuousOn.isOpen_inter_preimage hW hV),
    ⟨hm, hz, hgz⟩, (hf.comp_inter hg).mono inter_subset_right, ?_⟩
  intro w hw
  have hx : ψ ((extChartAt D z).symm w) ∈ (extChartAt J (ψ z)).source := hB hw.2.1
  have eq := eg (x := w) ⟨hw.1, hw.2.2.1⟩
  have ht : writtenInExtChartAt D J z ψ w ∈ (extChartAt J (ψ z)).target :=
    writtenInExtChartAt_mapsTo ⟨hw.1, hx⟩
  rw [Function.comp_apply, ← eq, ← ef ⟨ht, eq.symm ▸ hw.2.2.2⟩]
  change _ = extChartAt I (φ (ψ z)) (φ ((extChartAt J (ψ z)).symm
    (writtenInExtChartAt D J z ψ w)))
  rw [extChartAt_symm_writtenInExtChartAt hx]
  rfl

theorem of_contMDiff [IsManifold I ∞ M] [IsManifold J ∞ N] [J.Boundaryless]
    (hφ : ContMDiff J I ∞ φ) : ManifoldParameter J I φ := by
  refine ⟨hφ.continuous, ?_⟩
  intro y
  have ho := (continuousOn_extChartAt_symm (I := J) y).isOpen_inter_preimage
    (isOpen_extChartAt_target y) ((isOpen_extChartAt_source (I := I) (φ y)).preimage hφ.continuous)
  refine ⟨_, _, ho, ⟨mem_extChartAt_target y, ?_⟩,
    (contMDiff_iff.mp hφ).2 y (φ y), fun _ _ => rfl⟩
  change φ ((extChartAt J y).symm (extChartAt J y y)) ∈ (extChartAt I (φ y)).source
  rw [(extChartAt J y).left_inv (mem_extChartAt_source y)]
  exact mem_extChartAt_source _

end ManifoldParameter

end GlobalResolutions.Kernel.Bar
