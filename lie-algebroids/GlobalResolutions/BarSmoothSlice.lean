module

public import GlobalResolutions.BarCharts

@[expose] public section

/-!
# Relative smoothness at a single parameter

Smooth family data restrict to a smooth slice. To apply an equation
at a fixed parameter one can work over the real line with that slice.
-/

open Set GlobalResolutions.Kernel.Twist
open scoped ContDiff Manifold

namespace GlobalResolutions.Kernel.Bar

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {p k : ℕ}

/-- At x every ordinary component has a smooth ambient extension locally in
the simplex variables. The parameter type is arbitrary. -/
def SmoothSliceAt (u : Forms E A p) (x : E) : Prop :=
  ∀ d t, t ∈ ordered p →
    ∃ (U : Set (Times p)) (a : Times p → Times p [⋀^Fin d.val]→L[ℝ] A),
      IsOpen U ∧ t ∈ U ∧ ContDiffOn ℝ ∞ a U ∧
        EqOn (fun s => u d (x, s)) a (ordered p ∩ U)

/-- View a single slice as a constant family over the real line. -/
theorem SmoothSliceAt.freeze {u : Forms E A p} {x : E} (h : SmoothSliceAt u x) :
    SmoothForms univ (changeParameter (fun _ : ℝ => x) u) := by
  rintro d ⟨_, t⟩ ⟨-, ht⟩
  obtain ⟨U, a, ho, hm, ha, he⟩ := h d t ht
  refine ⟨univ ×ˢ U, fun z => a z.2, isOpen_univ.prod ho, ⟨mem_univ _, hm⟩,
    ha.comp contDiffOn_snd (fun _ h => h.2), ?_⟩
  exact fun _ hy => he ⟨hy.1.2, hy.2.2⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem SmoothForms.slice {u : Forms E A p} {P : Set E} {x : E}
    (h : SmoothForms P u) (hx : x ∈ P) : SmoothSliceAt u x := by
  intro d t ht
  obtain ⟨U, a, ho, hm, ha, he⟩ := h d (x, t) ⟨hx, ht⟩
  let L := fun s : Times p => (x, s)
  have hl : ContDiff ℝ ∞ L := contDiff_const.prodMk contDiff_id
  refine ⟨L ⁻¹' U, a ∘ L, ho.preimage hl.continuous, hm,
    ha.comp hl.contDiffOn (mapsTo_preimage L U), ?_⟩
  exact fun _ hy => he ⟨⟨hx, hy.1⟩, hy.2⟩

theorem ChartSmooth.slice {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H} {f : Input k → Forms M A p}
    (h : ChartSmooth I f) (x : M) (i : Input k) : SmoothSliceAt (f i) x := by
  obtain ⟨V, _, hv, hs⟩ := h x
  have hf := (hs i).slice (x := extChartAt I x x) ⟨mem_extChartAt_target x, hv⟩
  intro d t ht
  simpa only [family, Function.comp_apply, changeParameter, (extChartAt I x).left_inv
    (mem_extChartAt_source x)] using hf d t ht

end GlobalResolutions.Kernel.Bar
