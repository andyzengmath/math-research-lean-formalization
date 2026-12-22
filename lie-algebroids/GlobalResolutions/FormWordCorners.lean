module

public import GlobalResolutions.FormCorners
public import GlobalResolutions.FormRegrouping

@[expose] public section

/-!
# Individual form integrals up to the corners

A common extension of the coefficient forms identifies the derivatives of
each original word and the grouped sum with the corresponding open-chart
derivatives. This also identifies the limits of arbitrary finite word sums.
-/

open Filter Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.FormSeries

open NormalSeries
open WordCount.Word (extra)
open DerivativeBoundsOn (within_eq_extension)

variable {I L E A : Type*} [Finite I] [Finite L] {deg : L → ℕ} {d k a : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (S : FormSeries I L deg d k a) (f : ∀ i : I ⊕ L, Coefficient E A d (extra deg i))
    {P : Set E}

private theorem integral_smooth_on {U : Set E} {W : Set (E × Times (d + 1))}
    (hU : IsOpen U) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) W)
    (hin : U ×ˢ ordered (d + 1) ⊆ W) (hW : IsOpen W) (j : Σ n, ↥(S.words n)) :
    ContDiffOn ℝ ∞ (S.integral f j.1 j.2.val) U := by
  rw [S.integral_eq f hU hf hin]
  exact (((S.family f hU hf hin).term j.1 j.2.val).differentiate hU
    ((S.controlled f hU hf hin hW).localBounds j.2.property)).1

/-- Every selected word integral is smooth up to the faces of the parameter chart. -/
theorem integral_smooth_within (h : LocalCoefficients P f) (j : Σ n, ↥(S.words n)) :
    ContDiffOn ℝ ∞ (S.integral f j.1 j.2.val) P := by
  obtain ⟨U, W, g, hU, hPU, hW, hin, hg, he⟩ := h.extend
  exact (S.integral_smooth_on g hU hg hin hW j).congr_mono
    (fun _ hx => S.integral_congr he j.1 j.2.val hx) hPU

/-- Absolute normal convergence, termwise differentiation and compact-uniform convergence
of the individual word integrals with derivatives taken within the parameter chart. -/
theorem word_series_within (h : LocalCoefficients P f) (hP : UniqueDiffOn ℝ P) :
    (∀ K ⊆ P, IsCompact K → ∀ m : ℕ, Summable fun j : Σ n, ↥(S.words n) =>
      ⨆ x : K, ‖iteratedFDerivWithin ℝ m (S.integral f j.1 j.2.val) P x‖) ∧
    (∀ m : ℕ, EqOn (iteratedFDerivWithin ℝ m (fun x => ∑' n, S.group f n x) P)
      (fun x => ∑' j : Σ n, ↥(S.words n),
        iteratedFDerivWithin ℝ m (S.integral f j.1 j.2.val) P x) P) ∧
    ∀ K ⊆ P, IsCompact K → ∀ m : ℕ, TendstoUniformlyOn
      (fun t : Finset (Σ n, ↥(S.words n)) => fun x =>
        ∑ j ∈ t, iteratedFDerivWithin ℝ m (S.integral f j.1 j.2.val) P x)
      (iteratedFDerivWithin ℝ m (fun x => ∑' n, S.group f n x) P) atTop K := by
  obtain ⟨U, W, g, hU, hPU, hW, hin, hg, he⟩ := h.extend
  have term (m : ℕ) (j : Σ n, ↥(S.words n)) :=
    within_eq_extension hU (S.integral_smooth_on g hU hg hin hW j) hP hPU
      (S.integral_congr he j.1 j.2.val) m
  have total (m : ℕ) :=
    within_eq_extension (u := fun x => ∑' n, S.group f n x) hU
      ((S.derivatives g hU hg hin hW).contDiffOn_tsum hU (S.smooth g hU hg hin hW))
      hP hPU (fun _ hx => tsum_congr fun n => S.group_congr he n hx) m
  refine ⟨?_, ?_, ?_⟩
  · intro K hKP hK m
    refine (S.summable_sup_norm_words g hU hg hin hW (hKP.trans hPU) hK m).congr ?_
    exact fun j => iSup_congr fun x : K => congrArg norm (term m j (hKP x.property)).symm
  · intro m x hx
    rw [total m hx, S.iteratedFDeriv_tsum_words g hU hg hin hW m (hPU hx)]
    exact tsum_congr fun j => (term m j hx).symm
  · intro K hKP hK m
    have hlim := S.tendstoUniformlyOn_words g hU hg hin hW (hKP.trans hPU) hK m
    refine (hlim.congr_right ((total m).symm.mono hKP)).congr (Eventually.of_forall ?_)
    exact fun _ _ hx => Finset.sum_congr rfl fun j _ => (term m j (hKP hx)).symm

end GlobalResolutions.Kernel.FormSeries
