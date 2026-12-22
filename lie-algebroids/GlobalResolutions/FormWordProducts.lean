module

public import GlobalResolutions.FormProductCorners
public import GlobalResolutions.FormWordCorners
public import GlobalResolutions.RegroupedProducts

@[expose] public section

/-!
# Products indexed by two individual words

The integration regions of the two words can have different dimensions.
The convergence statement allows partial sums over arbitrary finite sets
of pairs, as needed when regrouping the cut terms.
-/

open Filter Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.FormSeries

open NormalSeries
open WordCount.Word (extra)

variable {I L J M E A : Type*} {deg : L → ℕ} {d k a : ℕ} {deg' : M → ℕ} {d' k' a' : ℕ}
    [NormedRing A] [NormedAlgebra ℝ A]
    (S : FormSeries I L deg d k a) (f : ∀ i : I ⊕ L, Coefficient E A d (extra deg i))

/-- The actual word integral indexed by its connection count and selected code. -/
def selected (i : Σ n, ↥(S.words n)) : E → A := S.integral f i.1 i.2.val

theorem group_eq_sum (n : ℕ) (x : E) :
    S.group f n x = ∑ i, S.selected f ⟨n, i⟩ x :=
  (Finset.sum_coe_sort (S.words n) fun w => S.integral f n w x).symm

variable [Finite I] [Finite L] [Finite J] [Finite M] [CompleteSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
    (hf : LocalCoefficients P f)
    (T : FormSeries J M deg' d' k' a') (g : ∀ i : J ⊕ M, Coefficient E A d' (extra deg' i))
    (hg : LocalCoefficients P g) (hP : UniqueDiffOn ℝ P)

include hf hg hP

/-- Normal convergence, termwise differentiation, and convergence over all finite subsets
for ordered pairs of individual words. -/
theorem word_product_series_within :
    let D := fun (m : ℕ) (p : (Σ n, ↥(S.words n)) × (Σ n, ↥(T.words n))) =>
      iteratedFDerivWithin ℝ m (fun y => S.selected f p.1 y * T.selected g p.2 y) P
    let H := fun x => (∑' n, S.group f n x) * ∑' n, T.group g n x
    (∀ K ⊆ P, IsCompact K → ∀ m, Summable fun p => ⨆ x : K, ‖D m p x‖) ∧
    (∀ m, EqOn (iteratedFDerivWithin ℝ m H P) (fun x => ∑' p, D m p x) P) ∧
    ∀ K ⊆ P, IsCompact K → ∀ m, TendstoUniformlyOn
      (fun t x => ∑ p ∈ t, D m p x) (iteratedFDerivWithin ℝ m H P) atTop K := by
  intro D H
  have hu : ∀ i, ContDiffOn ℝ ∞ (S.selected f i) P := S.integral_smooth_within f hf
  have hv : ∀ i, ContDiffOn ℝ ∞ (T.selected g i) P := T.integral_smooth_within g hg
  have bound (K : Set E) (hKP : K ⊆ P) (hK : IsCompact K) (m : ℕ) :=
    pair_majorant hP hKP hK hu hv ((S.word_series_within f hf hP).1 K hKP hK)
      ((T.word_series_within g hg hP).1 K hKP hK) m
  have he (m : ℕ) : EqOn (iteratedFDerivWithin ℝ m H P) (fun x => ∑' p, D m p x) P := by
    intro x hx
    obtain ⟨M, hM, _, hb⟩ := bound _ (singleton_subset_iff.mpr hx) isCompact_singleton m
    have hs : Summable (fun p => D m p x) :=
      .of_norm_bounded hM fun p => hb p x (mem_singleton x)
    exact ((S.product_series_within f hf T g hg hP).2.1 m hx).trans
      (regroup_pairs hP hx hu hv (S.group_eq_sum f) (T.group_eq_sum g) m hs)
  refine ⟨?_, he, ?_⟩
  · intro K hKP hK m
    obtain ⟨M, hM, hm, hb⟩ := bound K hKP hK m
    exact .of_nonneg_of_le (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _)
      (fun p => Real.iSup_le (fun x => hb p x x.property) (hm p)) hM
  · intro K hKP hK m
    obtain ⟨M, hM, _, hb⟩ := bound K hKP hK m
    exact (tendstoUniformlyOn_tsum hM hb).congr_right ((he m).symm.mono hKP)

end GlobalResolutions.Kernel.FormSeries
