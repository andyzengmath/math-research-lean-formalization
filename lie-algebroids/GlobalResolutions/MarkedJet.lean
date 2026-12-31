module

public import GlobalResolutions.BarDifferential
public import GlobalResolutions.FormSamples

@[expose] public section

/-!
# Bounds for sampled alternating fields

The direction list may be empty or contain foreign time axes. A
compact auxiliary domain supplies one bound for each fixed parameter.
-/

open MeasureTheory Set
open scoped ContDiff

namespace GlobalResolutions.Kernel.Bar

variable {E A V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] {P : Set E} {d : ℕ}

/-- Evaluate a form of any degree on the images of fixed vectors in a path jet. -/
theorem SmoothForm.contDiffOn_jet {a : ℕ} {f : Form E A (d + 1) a}
    (hf : SmoothForm P f) (u : Fin a → ℝ × Times d) :
    ContDiffOn ℝ ∞ (fun y : E × PathJet d => f (y.1, y.2.1) (fun j => y.2.2 (u j)))
      (P ×ˢ jetDomain d) := by
  have hs : ContDiffOn ℝ ∞ f (P ×ˢ ordered (d + 1)) := by
    refine contDiffOn_of_locally_contDiffOn fun y hy => ?_
    obtain ⟨U, g, hU, hyU, hg, he⟩ := hf y hy
    exact ⟨U, hU, hyU, (hg.mono inter_subset_right).congr he⟩
  have hp : ContDiffOn ℝ ∞ (fun y : E × PathJet d => f (y.1, y.2.1)) (P ×ˢ jetDomain d) :=
    hs.comp (contDiffOn_fst.prodMk contDiffOn_snd.fst) fun _ hy => ⟨hy.1, hy.2.1⟩
  have hv : ContDiffOn ℝ ∞ (fun y : E × PathJet d => fun j => y.2.2 (u j))
      (P ×ˢ jetDomain d) :=
    contDiffOn_pi.mpr fun _ => contDiffOn_snd.snd.clm_apply contDiffOn_const
  exact (ContinuousAlternatingMap.cpolynomialOn_apply (s := univ)).contDiffOn.comp
    (hp.prodMk hv) (mapsTo_univ _ _)

theorem bounds_of_compact_samples [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set V} {F : E × V → A} {x : E} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {z : Ω → V} (hK : IsCompact K) (hF : ContDiffOn ℝ ∞ F (P ×ˢ K))
    (hx : x ∈ P) (hm : AEStronglyMeasurable z μ) (hz : ∀ᵐ t ∂μ, z t ∈ K) :
    AEStronglyMeasurable (fun t => F (x, z t)) μ ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂μ, ‖F (x, z t)‖ ≤ C := by
  have hc : ContinuousOn (fun v => F (x, v)) K :=
    (hF.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ h => ⟨hx, h⟩)).continuousOn
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  exact ⟨factor_measurable (f := fun _ : Unit => F) (fun _ => hF) (Subset.refl _) () hx hm hz,
    max 0 C, le_max_left _ _, hz.mono fun t h => (hC (z t) h).trans (le_max_right 0 C)⟩

end GlobalResolutions.Kernel.Bar
