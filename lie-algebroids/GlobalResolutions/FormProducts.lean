module

public import GlobalResolutions.DerivativeProducts
public import GlobalResolutions.FormSeries

@[expose] public section

/-!
# Products of grouped form integrals

The two series may have different labels, degrees and integration domains.
Their common parameter chart gives uniform estimates on compact sets, while
the product keeps the order of the two algebra-valued factors.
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

/-- Compact-local factorial bounds for every derivative of the grouped form integrals. -/
theorem derivatives : DerivativeBoundsOn (S.group f) U := by
  let := Fintype.ofFinite L
  rw [S.group_eq f hU hf hin]
  exact (S.controlled f hU hf hin hW).derivatives hU

/-- Every grouped integral is smooth on the parameter chart. -/
theorem smooth (n : ℕ) : ContDiffOn ℝ ∞ (S.group f n) U := by
  rw [S.group_eq f hU hf hin]
  exact (S.controlled f hU hf hin hW).smooth hU n

variable {J M : Type*} [Finite J] [Finite M] {deg' : M → ℕ} {d' k' a' : ℕ}
    (T : FormSeries J M deg' d' k' a') (g : ∀ i : J ⊕ M, Coefficient E A d' (extra deg' i))
    {V : Set (E × Times (d' + 1))} (hg : ∀ i, ContDiffOn ℝ ∞ (g i) V)
    (hj : U ×ˢ ordered (d' + 1) ⊆ V) (hV : IsOpen V)

include hg hj hV

/-- Absolute normal convergence of the differentiated products on each compact set. -/
theorem summable_sup_norm_iteratedFDeriv_mul (hKU : K ⊆ U) (hK : IsCompact K) (m : ℕ) :
    Summable fun p : ℕ × ℕ => ⨆ x : K,
      ‖iteratedFDeriv ℝ m (fun y => S.group f p.1 y * T.group g p.2 y) x‖ :=
  (S.derivatives f hU hf hin hW).summable_sup_norm_iteratedFDeriv_mul
    (T.derivatives g hU hg hj hV) hU (S.smooth f hU hf hin hW) (T.smooth g hU hg hj hV)
    hKU hK m

/-- Differentiate the product of the two form series in the given factor order. -/
theorem iteratedFDeriv_tsum_mul (m : ℕ) :
    EqOn (iteratedFDeriv ℝ m (fun x => (∑' n, S.group f n x) * ∑' n, T.group g n x))
      (fun x => ∑' p : ℕ × ℕ,
        iteratedFDeriv ℝ m (fun y => S.group f p.1 y * T.group g p.2 y) x) U :=
  (S.derivatives f hU hf hin hW).iteratedFDeriv_tsum_mul
    (T.derivatives g hU hg hj hV) hU (S.smooth f hU hf hin hW) (T.smooth g hU hg hj hV) m

/-- Partial sums over arbitrary finite subsets of pairs converge uniformly on compact sets. -/
theorem tendstoUniformlyOn_iteratedFDeriv_mul (hKU : K ⊆ U) (hK : IsCompact K) (m : ℕ) :
    TendstoUniformlyOn
      (fun t : Finset (ℕ × ℕ) => fun x => ∑ p ∈ t,
        iteratedFDeriv ℝ m (fun y => S.group f p.1 y * T.group g p.2 y) x)
      (iteratedFDeriv ℝ m (fun x => (∑' n, S.group f n x) * ∑' n, T.group g n x)) atTop K :=
  (S.derivatives f hU hf hin hW).tendstoUniformlyOn_iteratedFDeriv_mul
    (T.derivatives g hU hg hj hV) hU (S.smooth f hU hf hin hW) (T.smooth g hU hg hj hV)
    hKU hK m

end GlobalResolutions.Kernel.FormSeries
