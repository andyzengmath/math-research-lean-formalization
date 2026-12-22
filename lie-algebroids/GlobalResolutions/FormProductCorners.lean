module

public import GlobalResolutions.DerivativeProductRestriction
public import GlobalResolutions.FormCorners

@[expose] public section

/-!
# Products of two form series up to the corners

The two families have independent sets of coefficients and may use
different simplex dimensions. Intersect the parameter neighborhoods
after extending their coefficients.
-/

open Filter Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.FormSeries

open NormalSeries
open WordCount.Word (extra)

variable {I L J M E A : Type*} [Finite I] [Finite L] [Finite J] [Finite M]
    {deg : L → ℕ} {d k a : ℕ} {deg' : M → ℕ} {d' k' a' : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {P : Set E}

/-- Compact-uniform convergence and termwise differentiation for the ordered product,
summed over arbitrary finite subsets of pairs of connection counts. -/
theorem product_series_within
    (S : FormSeries I L deg d k a) (f : ∀ i : I ⊕ L, Coefficient E A d (extra deg i))
    (hf : LocalCoefficients P f)
    (T : FormSeries J M deg' d' k' a') (g : ∀ i : J ⊕ M, Coefficient E A d' (extra deg' i))
    (hg : LocalCoefficients P g) (hP : UniqueDiffOn ℝ P) :
    (∀ K ⊆ P, IsCompact K → ∀ m : ℕ, Summable fun p : ℕ × ℕ => ⨆ x : K,
      ‖iteratedFDerivWithin ℝ m (fun y => S.group f p.1 y * T.group g p.2 y) P x‖) ∧
    (∀ m : ℕ, EqOn
      (iteratedFDerivWithin ℝ m (fun x => (∑' n, S.group f n x) * ∑' n, T.group g n x) P)
      (fun x => ∑' p : ℕ × ℕ,
        iteratedFDerivWithin ℝ m (fun y => S.group f p.1 y * T.group g p.2 y) P x) P) ∧
    ∀ K ⊆ P, IsCompact K → ∀ m : ℕ, TendstoUniformlyOn
      (fun t : Finset (ℕ × ℕ) => fun x => ∑ p ∈ t,
        iteratedFDerivWithin ℝ m (fun y => S.group f p.1 y * T.group g p.2 y) P x)
      (iteratedFDerivWithin ℝ m (fun x => (∑' n, S.group f n x) * ∑' n, T.group g n x) P)
      atTop K := by
  obtain ⟨U, u, hU, hPU, hu, bu, eu⟩ := S.extend_groups f hf
  obtain ⟨V, v, hV, hPV, hv, bv, ev⟩ := T.extend_groups g hg
  have b₁ : DerivativeBoundsOn u (U ∩ V) :=
    fun K hK => bu K (hK.trans inter_subset_left)
  have b₂ : DerivativeBoundsOn v (U ∩ V) :=
    fun K hK => bv K (hK.trans inter_subset_right)
  exact b₁.product_series_restrict b₂ (hU.inter hV)
    (fun n => (hu n).mono inter_subset_left) (fun n => (hv n).mono inter_subset_right)
    hP (subset_inter hPU hPV) eu ev

end GlobalResolutions.Kernel.FormSeries
