module

public import GlobalResolutions.FormSeries
public import GlobalResolutions.WordRegrouping

@[expose] public section

/-!
# Normal convergence of the individual form integrals

The shuffle formula and its expansion give equal integral functions for
each word. This identifies their derivatives at every order, with the
original word index throughout.
-/

open Filter Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.FormSeries

open NormalSeries
open WordCount.Word (extra)

variable {I L E A : Type*} [Finite I] [Finite L] {deg : L → ℕ} {d k a : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (S : FormSeries I L deg d k a) (f : ∀ i : I ⊕ L, Coefficient E A d (extra deg i))
    {U K : Set E} {W : Set (E × Times (d + 1))}
    (hU : IsOpen U) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) W)
    (hin : U ×ˢ ordered (d + 1) ⊆ W) (hW : IsOpen W)

include hU hf hin hW

/-- The derivative supremum norms are summable before grouping by connection count. -/
theorem summable_sup_norm_words (hKU : K ⊆ U) (hK : IsCompact K) (m : ℕ) :
    Summable fun j : Σ n, ↥(S.words n) =>
      ⨆ x : K, ‖iteratedFDeriv ℝ m (S.integral f j.1 j.2.val) x‖ := by
  let := Fintype.ofFinite L
  simp only [S.integral_eq f hU hf hin]
  exact (S.controlled f hU hf hin hW).summable_sup_norm_words hU hKU hK m

/-- The derivative of the grouped form series is the sum over individual words. -/
theorem iteratedFDeriv_tsum_words (m : ℕ) :
    EqOn (iteratedFDeriv ℝ m (fun x => ∑' n, S.group f n x))
      (fun x => ∑' j : Σ n, ↥(S.words n), iteratedFDeriv ℝ m (S.integral f j.1 j.2.val) x)
      U := by
  let := Fintype.ofFinite L
  simp only [S.integral_eq f hU hf hin, S.group_eq f hU hf hin]
  exact (S.controlled f hU hf hin hW).iteratedFDeriv_tsum_words hU m

/-- Partial sums over arbitrary finite sets of words converge uniformly on compact sets. -/
theorem tendstoUniformlyOn_words (hKU : K ⊆ U) (hK : IsCompact K) (m : ℕ) :
    TendstoUniformlyOn
      (fun t : Finset (Σ n, ↥(S.words n)) => fun x =>
        ∑ j ∈ t, iteratedFDeriv ℝ m (S.integral f j.1 j.2.val) x)
      (iteratedFDeriv ℝ m (fun x => ∑' n, S.group f n x)) atTop K := by
  let := Fintype.ofFinite L
  simp only [S.integral_eq f hU hf hin, S.group_eq f hU hf hin]
  exact (S.controlled f hU hf hin hW).tendstoUniformlyOn_words hU hKU hK m

end GlobalResolutions.Kernel.FormSeries
