module

public import GlobalResolutions.BarCharts
public import GlobalResolutions.BarSmoothSlice
public import GlobalResolutions.ScalarFamilyParameter
public import GlobalResolutions.ManifoldParameter

@[expose] public section

/-!
# Joint smoothness on a parameter chart

Each form degree can be checked locally along the simplex over one
parameter. Compactness supplies a common parameter neighborhood. Changes
of parameter at a corner use ambient extensions only on a neighborhood
of the chart center.
-/

open Filter Set GlobalResolutions.Kernel.Twist
open scoped Manifold ContDiff

namespace GlobalResolutions.Kernel.Bar

variable {E H M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [NormedRing A] [NormedAlgebra ℝ A] {p k : ℕ}

/-- Joint local extensions of one relative family in the chart at x. -/
def ChartSmoothAt (I : ModelWithCorners ℝ E H) (U : Forms M A p) (x : M) : Prop :=
  ∃ V : Set E, IsOpen V ∧ extChartAt I x x ∈ V ∧
    SmoothForms ((extChartAt I x).target ∩ V) (changeParameter (extChartAt I x).symm U)

/-- Finitely many independent slot neighborhoods suffice, including in arity zero. -/
theorem chartSmooth_iff_forall {f : Input k → Forms M A p} :
    ChartSmooth I f ↔ ∀ x i, ChartSmoothAt I (f i) x := by
  constructor
  · intro hf x i
    obtain ⟨V, ho, hx, hs⟩ := hf x
    exact ⟨V, ho, hx, hs i⟩
  · intro hf x
    choose V ho hm hs using hf x
    refine ⟨⋂ i, V i, isOpen_iInter_of_finite ho, mem_iInter.mpr hm, fun i => ?_⟩
    have h : (extChartAt I x).target ∩ (⋂ i, V i) ⊆ (extChartAt I x).target ∩ V i :=
      fun _ hv => ⟨hv.1, mem_iInter.mp hv.2 i⟩
    exact (hs i).changeParameter (SmoothParameter.restrict h)

variable {U : Forms M A p} {x : M}

theorem ChartSmoothAt.slice (h : ChartSmoothAt I U x) : SmoothSliceAt U x := by
  obtain ⟨_, _, hx, hs⟩ := h
  intro d t ht
  simpa only [changeParameter, (extChartAt I x).left_inv (mem_extChartAt_source x)]
    using hs.slice (x := extChartAt I x x) ⟨mem_extChartAt_target x, hx⟩ d t ht

/-- Each local extension must agree on neighboring chart points and simplex times. -/
theorem chartSmoothAt_iff_local :
    ChartSmoothAt I U x ↔ ∀ (d : Fin (p + 1)) (t : Times p), t ∈ ordered p →
      ∃ (W : Set (E × Times p)) (g : Form E A p d.val),
        IsOpen W ∧ (extChartAt I x x, t) ∈ W ∧ ContDiffOn ℝ ∞ g W ∧
        EqOn (changeParameter (extChartAt I x).symm U d) g
          (((extChartAt I x).target ×ˢ ordered p) ∩ W) := by
  constructor
  · rintro ⟨V, ho, hx, hs⟩ d t ht
    obtain ⟨W, g, hW, hm, hg, he⟩ :=
      hs d (extChartAt I x x, t) ⟨⟨mem_extChartAt_target x, hx⟩, ht⟩
    exact ⟨Prod.fst ⁻¹' V ∩ W, g, (ho.preimage continuous_fst).inter hW, ⟨hx, hm⟩,
      hg.mono inter_subset_right,
      fun _ hz => he ⟨⟨⟨hz.1.1, hz.2.1⟩, hz.1.2⟩, hz.2.2⟩⟩
  · intro h
    choose W g ho hm hg he using fun d (t : ordered p) => h d t.val t.property
    let D := ⋂ d, ⋃ t, W d t
    have hD : IsOpen D := isOpen_iInter_of_finite fun d => isOpen_iUnion (ho d)
    have hin : {extChartAt I x x} ×ˢ ordered p ⊆ D := by
      rintro ⟨y, t⟩ ⟨hy, ht⟩
      obtain rfl : y = extChartAt I x x := hy
      exact mem_iInter.mpr fun d => mem_iUnion.mpr ⟨⟨t, ht⟩, hm d _⟩
    obtain ⟨V, T, hV, _, hx, hT, hsub⟩ :=
      generalized_tube_lemma isCompact_singleton (isCompact_ordered p) hD hin
    refine ⟨V, hV, hx (mem_singleton _), ?_⟩
    intro d z hz
    have hzD : z ∈ D := hsub ⟨hz.1.2, hT hz.2⟩
    obtain ⟨t, ht⟩ := mem_iUnion.mp (mem_iInter.mp hzD d)
    exact ⟨W d t, g d t, ho d t, ht, hg d t,
      fun _ hw => he d t ⟨⟨hw.1.1.1, hw.1.2⟩, hw.2⟩⟩

/-- Local extension gives joint manifold smoothness of each component at a corner. -/
theorem ChartSmoothAt.contMDiffWithinAt (h : ChartSmoothAt I U x) (d : Fin (p + 1))
    {t : Times p} (ht : t ∈ ordered p) :
    ContMDiffWithinAt (I.prod 𝓘(ℝ, Times p)) 𝓘(ℝ, Times p [⋀^Fin d.val]→L[ℝ] A)
      ∞ (U d) (univ ×ˢ ordered p) (x, t) := by
  obtain ⟨W, g, ho, hm, hg, he⟩ := chartSmoothAt_iff_local.mp h d t ht
  let j : M × Times p → E × Times p := fun z => (extChartAt I x z.1, z.2)
  have hj : ContMDiffAt (I.prod 𝓘(ℝ, Times p)) 𝓘(ℝ, E × Times p) ∞ j (x, t) :=
    (contMDiffAt_extChartAt.comp (x, t) contMDiffAt_fst).prodMk_space contMDiffAt_snd
  have eq (z : M × Times p) (hz : z.1 ∈ (extChartAt I x).source)
      (htz : z.2 ∈ ordered p) (hw : j z ∈ W) : U d z = g (j z) := by
    simpa only [j, changeParameter, (extChartAt I x).left_inv hz] using
      he (x := j z) ⟨⟨(extChartAt I x).map_source hz, htz⟩, hw⟩
  have hs := (hg.contDiffAt (ho.mem_nhds hm)).contMDiffAt.comp (x, t) hj
  refine hs.contMDiffWithinAt.congr_of_eventuallyEq ?_ (eq _ (mem_extChartAt_source x) ht hm)
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [continuousAt_fst.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) x),
    hj.continuousAt.preimage_mem_nhds (ho.mem_nhds hm)] with z hz hw hs
  exact eq z hz hs.2 hw

variable {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} {φ : N → M} {y : N}

/-- A smooth ambient extension of the parameter map in coordinates need
only agree on the source chart target. -/
theorem ChartSmoothAt.changeParameter (h : ChartSmoothAt I U (φ y))
    (hφ : ContinuousAt φ y)
    (hs : ∃ (W : Set F) (g : F → E), IsOpen W ∧ extChartAt J y y ∈ W ∧
      ContDiffOn ℝ ∞ g W ∧ EqOn (writtenInExtChartAt J I y φ) g ((extChartAt J y).target ∩ W)) :
    ChartSmoothAt J (Bar.changeParameter φ U) y := by
  obtain ⟨V, hV, hx, hu⟩ := h
  obtain ⟨W, g, hW, hy, hg, he⟩ := hs
  have hc := (continuousAt_extChartAt_symm (I := J) y).tendsto
  rw [(extChartAt J y).left_inv (mem_extChartAt_source y)] at hc
  obtain ⟨D, hd, hD, hm⟩ := mem_nhds_iff.mp
    ((hφ.tendsto.comp hc) (extChartAt_source_mem_nhds (I := I) (φ y)))
  have hgy : g (extChartAt J y y) ∈ V := by
    rw [← he ⟨mem_extChartAt_target y, hy⟩,
      writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source y)]
    exact hx
  let R := D ∩ (W ∩ g ⁻¹' V)
  let Q := (extChartAt J y).target ∩ R
  refine ⟨R, hD.inter (hg.continuousOn.isOpen_inter_preimage hW hV), ⟨hm, hy, hgy⟩, ?_⟩
  have hp : SmoothParameter (writtenInExtChartAt J I y φ) Q
      ((extChartAt I (φ y)).target ∩ V) := by
    apply SmoothParameter.of_extends
    · intro z hz
      exact ⟨writtenInExtChartAt_mapsTo ⟨hz.1, hd hz.2.1⟩,
        (he ⟨hz.1, hz.2.2.1⟩).symm ▸ hz.2.2.2⟩
    · exact ⟨W, g, hW, fun _ hz => hz.2.2.1, hg, fun _ hz => he ⟨hz.1, hz.2.2.1⟩⟩
  intro d z hz
  obtain ⟨B, f, ho, hb, hf, eq⟩ := hu.changeParameter hp d z hz
  refine ⟨B, f, ho, hb, hf, ?_⟩
  intro w hw
  have hround := extChartAt_symm_writtenInExtChartAt (f := φ) (I := J) (I' := I)
    (x := y) (z := w.1) (hd hw.1.1.2.1)
  simpa only [Bar.changeParameter, hround] using eq hw

/-- For a boundaryless source, smoothness of the parameter map supplies
the extension on an open chart domain. The target may have corners. -/
theorem ChartSmoothAt.changeParameter_of_contMDiff
    [IsManifold I ∞ M] [IsManifold J ∞ N] [J.Boundaryless]
    (h : ChartSmoothAt I U (φ y)) (hφ : ContMDiff J I ∞ φ) :
    ChartSmoothAt J (Bar.changeParameter φ U) y := by
  exact h.changeParameter hφ.continuous.continuousAt ((ManifoldParameter.of_contMDiff hφ).smooth y)

end GlobalResolutions.Kernel.Bar
