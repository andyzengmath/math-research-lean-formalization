module

public import GlobalResolutions.ManifoldScalarPullback

@[expose] public section

/-!
# Gluing over the parameter manifold

Agreement on overlaps is tested at the parameters of the overlap and
on the closed simplex. A local representative only needs to be smooth
at the parameters of its own open set.
-/

open Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ManifoldScalar

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {p : ℕ} {U V : Forms M ℝ p}

theorem chart_congr {x : M} (hu : ChartSmoothAt I U x)
    (he : ∀ᶠ y in 𝓝 x, Projected.EqOnSlice y V U) : ChartSmoothAt I V x := by
  obtain ⟨W, ho, hx, hs⟩ := hu
  have hc := (continuousAt_extChartAt_symm (I := I) x).tendsto
  rw [extChartAt_to_inv x] at hc
  obtain ⟨D, hd, hD, hm⟩ := mem_nhds_iff.mp (hc he)
  refine ⟨W ∩ D, ho.inter hD, ⟨hx, hm⟩, ?_⟩
  intro k z hz
  obtain ⟨B, f, hb, hzB, hf, ef⟩ := hs k z ⟨⟨hz.1.1, hz.1.2.1⟩, hz.2⟩
  refine ⟨B, f, hb, hzB, hf, ?_⟩
  intro w hw
  have eg : Projected.EqOnSlice ((extChartAt I x).symm w.1) V U := hd hw.1.1.2.2
  exact (eg k w.2 hw.1.2).trans (ef ⟨⟨⟨hw.1.1.1, hw.1.1.2.1⟩, hw.1.2⟩, hw.2⟩)

theorem gluing {ι : Type*} (I : ModelWithCorners ℝ E H)
    (W : ι → Set M) (ho : ∀ i, IsOpen (W i)) (hc : ∀ x, ∃ i, x ∈ W i)
    (F : ι → Forms M ℝ p) (hs : ∀ i x, x ∈ W i → ChartSmoothAt I (F i) x)
    (he : ∀ i j x, x ∈ W i → x ∈ W j → Projected.EqOnSlice x (F i) (F j)) :
    ∃! a : Space I M p, ∀ i x (hx : x ∈ W i),
      atParam I x p a = ScalarSlice.ofForm (hs i x hx).slice := by
  choose index hm using hc
  let U : Forms M ℝ p := fun k z => F (index z.1) k z
  have agree (i : ι) (x : M) (hx : x ∈ W i) : Projected.EqOnSlice x U (F i) :=
    he _ i x (hm x) hx
  have hu : ∀ x, ChartSmoothAt I U x := by
    intro x
    apply chart_congr (hs _ x (hm x))
    filter_upwards [(ho _).mem_nhds (hm x)] with y hy
    exact agree _ y hy
  have happ (i : ι) (x : M) (hx : x ∈ W i) :
      atParam I x p (ofForm hu) = ScalarSlice.ofForm (hs i x hx).slice :=
    (ScalarSlice.ofForm_eq_iff (hu x).slice (hs i x hx).slice).mpr (agree i x hx)
  refine ⟨ofForm hu, happ, fun b hb => ext fun x => ?_⟩
  exact (hb _ x (hm x)).trans (happ _ x (hm x)).symm

end GlobalResolutions.Kernel.Bar.ManifoldScalar
