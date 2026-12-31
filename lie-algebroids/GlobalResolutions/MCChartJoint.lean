module

public import GlobalResolutions.MCJointPullback
public import GlobalResolutions.ManifoldParameter

@[expose] public section

/-!
# Families of base maps in parameter charts

A local ambient extension in a chosen chart may depend on the simplex
point. Compactness gives one parameter neighborhood on which these
extensions cover the whole simplex.
-/

open Filter Set
open scoped ContDiff Manifold

namespace GlobalResolutions.Kernel.Bar.MCFunctions

variable {D K M F H N : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace N] [ChartedSpace H N]
    {J : ModelWithCorners ℝ D K} {I : ModelWithCorners ℝ F H}
    {p q : ℕ} {σ : M → ↥(ordered p) → N}

/-- Joint smoothness in the chosen extended charts on the parameter manifold. -/
def ChartJoint (J : ModelWithCorners ℝ D K) (I : ModelWithCorners ℝ F H)
    (σ : M → ↥(ordered p) → N) : Prop :=
  ∀ x, ∃ V : Set D, IsOpen V ∧ extChartAt J x x ∈ V ∧
    Joint I (fun z : ↥((extChartAt J x).target ∩ V) => σ ((extChartAt J x).symm z.val))

/-- Joint smoothness can be checked near each parameter and simplex point. -/
theorem chartJoint_iff_local :
    ChartJoint J I σ ↔ ∀ (x : M) (t : ordered p),
      ∃ (W : Set (D × Times p)) (g : D × Times p → N),
        IsOpen W ∧ (extChartAt J x x, t.val) ∈ W ∧ ContMDiffOn 𝓘(ℝ, D × Times p) I ∞ g W ∧
        ∀ y ∈ (extChartAt J x).target, ∀ s : ordered p, (y, s.val) ∈ W →
          σ ((extChartAt J x).symm y) s = g (y, s.val) := by
  constructor
  · intro h x t
    obtain ⟨V, hV, hx, hs⟩ := h x
    obtain ⟨W, g, ho, hm, hg, he⟩ :=
      hs ⟨extChartAt J x x, mem_extChartAt_target x, hx⟩ t
    refine ⟨Prod.fst ⁻¹' V ∩ W, g, (hV.preimage continuous_fst).inter ho,
      ⟨hx, hm⟩, hg.mono inter_subset_right, ?_⟩
    exact fun y hy s hw => he ⟨y, hy, hw.1⟩ s hw.2
  · intro h x
    choose W g ho hm hg he using h x
    have hin : {extChartAt J x x} ×ˢ ordered p ⊆ ⋃ t, W t := by
      rintro ⟨y, t⟩ ⟨hy, ht⟩
      obtain rfl : y = extChartAt J x x := hy
      exact mem_iUnion.mpr ⟨⟨t, ht⟩, hm _⟩
    obtain ⟨V, T, hV, _, hx, hT, hsub⟩ :=
      generalized_tube_lemma isCompact_singleton (isCompact_ordered p) (isOpen_iUnion ho) hin
    refine ⟨V, hV, hx (mem_singleton _), ?_⟩
    intro y s
    have hy : (y.val, s.val) ∈ ⋃ t, W t := hsub ⟨y.property.2, hT s.property⟩
    obtain ⟨t, ht⟩ := mem_iUnion.mp hy
    exact ⟨W t, g t, ho t, ht, hg t, fun z r hzr => he t z.val z.property.1 r hzr⟩

theorem ChartJoint.slice (hσ : ChartJoint J I σ) (x : M) :
    ContMDiffOn 𝓘(ℝ, Times p) I ∞ (onTimes (σ x)) (ordered p) := by
  obtain ⟨V, _, hx, hs⟩ := hσ x
  have h := hs.slice ⟨extChartAt J x x, mem_extChartAt_target x, hx⟩
  simpa only [(extChartAt J x).left_inv (mem_extChartAt_source x)] using h

theorem ChartJoint.comp {G L T : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace L] [TopologicalSpace T] [ChartedSpace L T]
    {I' : ModelWithCorners ℝ G L} {f : N → T} (hσ : ChartJoint J I σ)
    (hf : ContMDiff I I' ∞ f) : ChartJoint J I' (fun x t => f (σ x t)) := by
  intro x
  obtain ⟨V, ho, hx, hs⟩ := hσ x
  exact ⟨V, ho, hx, hs.comp hf⟩

theorem ChartJoint.simplex (hσ : ChartJoint J I σ) (τ : SimplexMap p q) :
    ChartJoint J I (fun x (s : ordered q) => σ x ⟨τ.map s, τ.mapsTo_ordered s.property⟩) := by
  intro x
  obtain ⟨V, ho, hx, hs⟩ := hσ x
  exact ⟨V, ho, hx, hs.simplex τ⟩

/-- A change of parameter uses the coordinate extension only near the source
chart center, also when the source has corners. -/
theorem ChartJoint.change {E L T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace L] [TopologicalSpace T] [ChartedSpace L T]
    {J' : ModelWithCorners ℝ E L} {φ : T → M} (hσ : ChartJoint J I σ)
    (hφ : ManifoldParameter J' J φ) : ChartJoint J' I (σ ∘ φ) := by
  intro y
  obtain ⟨V, hV, hx, hs⟩ := hσ (φ y)
  obtain ⟨W, g, hW, hy, hg, he⟩ := hφ.smooth y
  have hc := (continuousAt_extChartAt_symm (I := J') y).tendsto
  rw [extChartAt_to_inv y] at hc
  obtain ⟨B, hb, hB, hm⟩ := mem_nhds_iff.mp
    ((hφ.continuous.continuousAt.tendsto.comp hc) (extChartAt_source_mem_nhds (I := J) (φ y)))
  have hgy : g (extChartAt J' y y) ∈ V := by
    rw [← he ⟨mem_extChartAt_target y, hy⟩,
      writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source y)]
    exact hx
  let R := B ∩ (W ∩ g ⁻¹' V)
  let Q := (extChartAt J' y).target ∩ R
  refine ⟨R, hB.inter (hg.continuousOn.isOpen_inter_preimage hW hV), ⟨hm, hy, hgy⟩, ?_⟩
  have hp : SmoothParameter (writtenInExtChartAt J' J y φ) Q
      ((extChartAt J (φ y)).target ∩ V) := by
    apply SmoothParameter.of_extends
    · intro z hz
      exact ⟨writtenInExtChartAt_mapsTo ⟨hz.1, hb hz.2.1⟩,
        (he ⟨hz.1, hz.2.2.1⟩).symm ▸ hz.2.2.2⟩
    · exact ⟨W, g, hW, fun _ hz => hz.2.2.1, hg, fun _ hz => he ⟨hz.1, hz.2.2.1⟩⟩
  have eq (z : Q) : (extChartAt J (φ y)).symm (writtenInExtChartAt J' J y φ z.val) =
      φ ((extChartAt J' y).symm z.val) :=
    extChartAt_symm_writtenInExtChartAt (hb z.property.2.1)
  have h := hs.change hp
  simpa only [Function.comp_apply, eq] using h

/-- On a Euclidean test open the chart criterion agrees with joint
smoothness on its underlying parameter set. -/
theorem chartJoint_open_iff (U : TopologicalSpace.Opens D) (I : ModelWithCorners ℝ F H)
    (σ : U → ↥(ordered p) → N) :
    ChartJoint 𝓘(ℝ, D) I σ ↔ Joint (P := (U : Set D)) I σ := by
  rw [chartJoint_iff_local]
  constructor
  · intro h u t
    let x : U := ⟨u.val, u.property⟩
    obtain ⟨W, g, ho, hm, hg, he⟩ := h x t
    let e := extChartAt 𝓘(ℝ, D) x
    have ht : IsOpen e.target := isOpen_extChartAt_target x
    refine ⟨W ∩ Prod.fst ⁻¹' e.target, g, ho.inter (ht.preimage continuous_fst),
      ⟨hm, mem_extChartAt_target x⟩, hg.mono inter_subset_left, ?_⟩
    intro y s hy
    have eq : e.symm y.val = y := Subtype.ext (e.right_inv hy.2)
    exact (congrArg (fun z : U => σ z s) eq.symm).trans (he y.val hy.2 s hy.1)
  · intro h x t
    obtain ⟨W, g, ho, hm, hg, he⟩ := h x t
    refine ⟨W, g, ho, hm, hg, ?_⟩
    intro y hy s hw
    let e := extChartAt 𝓘(ℝ, D) x
    have eq : (e.symm y).val = y := e.right_inv hy
    have hys : ((e.symm y).val, s.val) ∈ W := by rwa [eq]
    simpa only [eq] using he (e.symm y) s hys

end GlobalResolutions.Kernel.Bar.MCFunctions
