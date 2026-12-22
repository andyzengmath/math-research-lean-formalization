module

public import GlobalResolutions.TwistComponents
public import GlobalResolutions.FormCorners

@[expose] public section

/-!
# Integrability of the complete homogeneous expansion

A finite product of path-jet domains controls every supported shuffle at
the given parameter. A missing time direction kills a zero-form term
almost everywhere, and the degree count excludes all other unsupported
assignments.
-/

open Filter MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.Twist

open TimeShuffle

variable {I E A : Type*} {N d : ℕ} {r : I → ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing A] [NormedAlgebra ℝ A]
    {P : Set E} {x : E}

private theorem sampled_integrable (f : ∀ i, Coefficient E A d (r i))
    (hf : LocalCoefficients P f) (u : Fin N → DirectionLabel d r) (hx : x ∈ P) :
    Integrable (fun t => orderedProduct (fun i y =>
      sampleCoefficient f (u i) (y, (pathSamples d).atSlot i t)) x) (measure N d) := by
  let K : Set (Fin N → PathJet d) := univ.pi fun _ => jetDomain d
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_jetDomain d
  let z (t : Times N × Times d) (i : Fin N) := (pathSamples d).atSlot i t
  have hm : AEStronglyMeasurable z (measure N d) := by
    apply AEMeasurable.aestronglyMeasurable
    exact AEMeasurable.of_eval fun i => ((pathSamples d).measurable i).aemeasurable
  have hz : ∀ᵐ t ∂measure N d, z t ∈ K :=
    (ae_all_iff.mpr fun i : Fin N => (pathSamples d).mem i).mono fun _ ht i _ => ht i
  have hs (i : I) : ContDiffOn ℝ ∞ (f i) (P ×ˢ ordered (d + 1)) := by
    refine contDiffOn_of_locally_contDiffOn fun y hy => ?_
    obtain ⟨V, g, hV, hyV, hg, he⟩ := hf i y hy
    exact ⟨V, hV, hyV, (hg.mono inter_subset_right).congr he⟩
  let F (v : Fin N → DirectionLabel d r) : E × (Fin N → PathJet d) → A :=
    orderedProduct fun i p => sampleCoefficient f (v i) (p.1, p.2 i)
  have hF (v) : ContDiffOn ℝ ∞ (F v) (P ×ˢ K) := by
    refine contDiffOn_orderedProduct fun i => ?_
    have hproj := contDiff_apply ℝ (n := ∞) (fun _ : Fin N => PathJet d) i
    exact (contDiffOn_slotEval _ (hs (v i).1)).comp
      (contDiffOn_fst.prodMk (hproj.comp_contDiffOn contDiffOn_snd))
      (fun _ hp => ⟨hp.1, (hp.2 i (mem_univ _)).1⟩)
  have hc : ContinuousOn (fun p => F u (x, p)) K :=
    ((hF u).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ ht => ⟨hx, ht⟩)).continuousOn
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  have hI : Integrable (fun _ => C) (measure N d) := integrableOn_const (finite_volume N d).ne
  exact hI.mono' (factor_measurable hF (Subset.refl _) u hx hm hz)
    (hz.mono fun t ht => hC (z t) ht)

/-- The positive-degree word integral is defined for every degree pattern.
If the surplus misses d, the assignment type is empty. -/
theorem topValue_integrable (f : ∀ i, Coefficient E A d (r i))
    (hf : LocalCoefficients P f) (l : Fin N → I) (b : ℕ) (hx : x ∈ P) :
    Integrable (fun t => topValue f l b x t) (measure N d) := by
  by_cases h : (∑ i, r (l i)) = d
  · let a : (Σ i, Fin (r (l i))) ≃ Fin d :=
      Fintype.equivFinOfCardEq (by simp only [Fintype.card_sigma, Fintype.card_fin, h])
    refine Integrable.congr ?_ ((topValue_ae f l a b).mono fun _ ht => (ht x).symm)
    refine integrable_finsetSum _ fun σ _ => ?_
    exact (signMap A _).integrable_comp (sampled_integrable f hf (label l a σ) hx)
  · have : IsEmpty (Assignment (r ∘ l) d) := by
      refine ⟨fun e => h ?_⟩
      have hc := Fintype.card_congr e
      simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_sum, Function.comp_apply,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hc
      omega
    simp [topValue]

/-- Every raw homogeneous integral in a block term is Bochner integrable.
The zero-form components need no smoothness or measurability assumption. -/
theorem rawTerm_integrable (f : Components I E A d)
    (hf : LocalCoefficients (r := fun a : I × Fin (d + 1) => a.2.val) P (positiveForm f))
    (l : Fin N → I) (a : Fin N → Fin (d + 2)) (hx : x ∈ P) :
    Integrable (fun t => Raw.topValue (q := fun i => (a i).val) (fun i => f (l i) (a i))
      (∑ i, (a i).val) x t) (measure N d) := by
  by_cases hp : ∀ i, a i ≠ 0
  · obtain ⟨u, rfl⟩ : ∃ u : Fin N → Fin (d + 1), a = fun i => (u i).succ :=
      ⟨fun i => (a i).pred (hp i), funext fun i => (Fin.succ_pred _ _).symm⟩
    refine (topValue_integrable (positiveForm f) hf (fun i => (l i, u i))
      (∑ i, (u i).succ.val) hx).congr (Eventually.of_forall fun t => ?_)
    exact (Raw.topValue_succ (r := fun a : I × Fin (d + 1) => a.2.val)
      (positiveForm f) (fun i => (l i, u i)) _ x t).symm
  · obtain ⟨i, hi⟩ := not_forall_not.mp hp
    have hz := Raw.topValue_ae_zero (q := fun i => (a i).val) (fun i => f (l i) (a i))
      i (congrArg Fin.val hi) (∑ i, (a i).val)
    exact (integrable_zero _ A _).congr (hz.mono fun _ ht => (ht x).symm)

end GlobalResolutions.Kernel.Twist
