module

public import GlobalResolutions.KernelSeries

@[expose] public section

/-!
# Normal convergence before grouping kernel words

Sum the nonnegative estimates for individual integrals at each connection
count. The factorial bound on these sums controls the entire family of
words, including partial sums that take only part of a group.
-/

open Filter Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.Family

open NormalSeries

variable {E F L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U K : Set E} {p k d : ℕ} {formDegree : L → ℕ}
    {S : Family U F L formDegree p k d} [FiniteDimensional ℝ E] [Fintype L]

private theorem word_bound (h : S.Controlled) (hU : IsOpen U)
    (hKU : K ⊆ U) (hK : IsCompact K) (m : ℕ) :
    ∃ M : (Σ n, ↥(S.words n)) → ℝ, Summable M ∧ 0 ≤ M ∧
      ∀ (j : Σ n, ↥(S.words n)) x, x ∈ K →
        ‖iteratedFDeriv ℝ m (S.term j.1 j.2.val).integral x‖ ≤ M j := by
  obtain ⟨C, R, q, hC, hR, bound⟩ := h K hKU hK m
  let B (n : ℕ) (w : WordCount.Word L formDegree p k d n) :=
    C * (1 + ((n + w.higher + k : ℕ) : ℝ)) ^ q * R ^ (n + w.higher + k) /
      (n + w.higher + k).factorial
  have hB (n w) : 0 ≤ B n w := by
    unfold B
    positivity
  let M (j : Σ n, ↥(S.words n)) := B j.1 j.2.val
  have hM (j) : 0 ≤ M j := hB _ _
  refine ⟨M, ?_, hM, fun j x hx => ?_⟩
  · refine (summable_sigma_of_nonneg hM).mpr ⟨fun _ => Summable.of_finite, ?_⟩
    have total := FactorialBound.of_slotted_words S.words (fun n w (_ : Unit) => B n w)
      q hC hR (K := univ) fun n w _ _ _ => (Real.norm_of_nonneg (hB n w)).le
    refine (total.summable_norm (mem_univ ())).congr fun n => ?_
    simp only [M, tsum_fintype, Finset.sum_coe_sort]
    exact Real.norm_of_nonneg (Finset.sum_nonneg fun w _ => hB n w)
  · exact (S.term j.1 j.2.val).derivative_estimate hU (h.localBounds j.2.property) hKU
      (bound _ _ j.2.property) hx

/-- The supremum norms of the individual word derivatives are summable on each compact set. -/
theorem Controlled.summable_sup_norm_words (h : S.Controlled) (hU : IsOpen U)
    (hKU : K ⊆ U) (hK : IsCompact K) (m : ℕ) :
    Summable fun j : Σ n, ↥(S.words n) =>
      ⨆ x : K, ‖iteratedFDeriv ℝ m (S.term j.1 j.2.val).integral x‖ := by
  obtain ⟨M, hM, hM₀, bound⟩ := word_bound h hU hKU hK m
  exact .of_nonneg_of_le (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _)
    (fun j => Real.iSup_le (fun x => bound j x x.property) (hM₀ j)) hM

/-- Differentiate the grouped sum by summing the derivatives over all individual words. -/
theorem Controlled.iteratedFDeriv_tsum_words (h : S.Controlled) (hU : IsOpen U) (m : ℕ) :
    EqOn (iteratedFDeriv ℝ m (fun x => ∑' n, S.group n x))
      (fun x => ∑' j : Σ n, ↥(S.words n), iteratedFDeriv ℝ m (S.term j.1 j.2.val).integral x)
      U := by
  intro x hx
  obtain ⟨M, hM, _, bound⟩ := word_bound h hU (singleton_subset_iff.mpr hx) isCompact_singleton m
  have hs : Summable (fun j : Σ n, ↥(S.words n) =>
      iteratedFDeriv ℝ m (S.term j.1 j.2.val).integral x) :=
    .of_norm_bounded hM (fun j => bound j x (mem_singleton x))
  refine ((smooth_series h hU).2.1 m hx).trans (Eq.trans ?_ hs.tsum_sigma.symm)
  refine tsum_congr fun n => ?_
  have hd (w) (hw : w ∈ S.words n) : ContDiffAt ℝ m (S.term n w).integral x :=
    (((S.term n w).differentiate hU (h.localBounds hw)).1.contDiffAt
      (hU.mem_nhds hx)).of_le (by simp)
  rw [tsum_fintype]
  exact (iteratedFDeriv_fun_sum_apply hd).trans (Finset.sum_coe_sort (S.words n)
    (fun w => iteratedFDeriv ℝ m (S.term n w).integral x)).symm

/-- Finite subsets of the full word index give compact-uniform convergence at each order. -/
theorem Controlled.tendstoUniformlyOn_words (h : S.Controlled) (hU : IsOpen U)
    (hKU : K ⊆ U) (hK : IsCompact K) (m : ℕ) :
    TendstoUniformlyOn
      (fun t : Finset (Σ n, ↥(S.words n)) => fun x =>
        ∑ j ∈ t, iteratedFDeriv ℝ m (S.term j.1 j.2.val).integral x)
      (iteratedFDeriv ℝ m (fun x => ∑' n, S.group n x)) atTop K := by
  obtain ⟨M, hM, _, bound⟩ := word_bound h hU hKU hK m
  exact (tendstoUniformlyOn_tsum hM bound).congr_right
    ((h.iteratedFDeriv_tsum_words hU m).symm.mono hKU)

end GlobalResolutions.Kernel.Family
