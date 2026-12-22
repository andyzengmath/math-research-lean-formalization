module

public import GlobalResolutions.KernelIntegral
public import GlobalResolutions.WordCount

@[expose] public section

/-!
# From bounds on word integrands to smooth convergence

The bounded slots carry the surplus-degree constraint. The estimates
below are imposed on the integrands, before division by a factorial.
Constants may depend on the compact parameter set and derivative order.
-/

open Filter Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel

open NormalSeries

variable {E F L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set E} {p k d : ℕ} {formDegree : L → ℕ}

/-- At simplicial degree p the cube has p−1 free coordinates. A member of
the finite set in degree n has n connection slots and k morphism slots. -/
structure Family (U : Set E) (F L : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (formDegree : L → ℕ) (p k d : ℕ) where
  words : ∀ n, Finset (WordCount.Word L formDegree p k d n)
  term : ∀ n (w : WordCount.Word L formDegree p k d n), Word U F (n + w.higher + k) (p - 1)

namespace Family

variable (S : Family U F L formDegree p k d)

def group (n : ℕ) (x : E) : F := ∑ w ∈ S.words n, (S.term n w).integral x

/-- Polynomial times exponential growth is allowed at each derivative order.
No estimate on the integrated terms or on the series is assumed. -/
def Controlled : Prop :=
  ∀ K ⊆ U, IsCompact K → ∀ m, ∃ (C R : ℝ) (q : ℕ), 0 ≤ C ∧ 0 ≤ R ∧
    ∀ n w, w ∈ S.words n → (S.term n w).Bounded K m
      (C * (1 + ((n + w.higher + k : ℕ) : ℝ)) ^ q * R ^ (n + w.higher + k))

variable {S}

theorem Controlled.localBounds (h : S.Controlled) {n : ℕ} {w : WordCount.Word L formDegree p k d n}
    (hw : w ∈ S.words n) : (S.term n w).LocalBounds := by
  intro K hKU hK m
  obtain ⟨_, _, _, _, _, h⟩ := h K hKU hK m
  exact ⟨_, h n w hw⟩

variable [FiniteDimensional ℝ E]

theorem Controlled.smooth (h : S.Controlled) (hU : IsOpen U) (n : ℕ) :
    ContDiffOn ℝ ∞ (S.group n) U :=
  ContDiffOn.sum fun w hw => ((S.term n w).differentiate hU (h.localBounds hw)).1

variable [Fintype L]

theorem Controlled.derivatives (h : S.Controlled) (hU : IsOpen U) :
    DerivativeBoundsOn S.group U := by
  intro K hKU hK m
  obtain ⟨C, R, q, hC, hR, bound⟩ := h K hKU hK m
  have grouped := FactorialBound.of_slotted_words S.words
    (fun n w => iteratedFDeriv ℝ m (S.term n w).integral) q hC hR (K := K)
    (fun n w hw _ hx => (S.term n w).derivative_estimate hU (h.localBounds hw)
      hKU (bound n w hw) hx)
  obtain ⟨A, B, hA, hb⟩ := grouped
  refine ⟨A, B, hA, ?_⟩
  intro n x hx
  have hd (w) (hw : w ∈ S.words n) : ContDiffAt ℝ m (S.term n w).integral x :=
    (((S.term n w).differentiate hU (h.localBounds hw)).1.contDiffAt
      (hU.mem_nhds (hKU hx))).of_le (by simp)
  exact le_trans (le_of_eq (congrArg norm (iteratedFDeriv_fun_sum_apply hd))) (hb n x hx)

/-- Smoothness, termwise differentiation and compact-uniform convergence
of every iterated derivative for the grouped kernel series. -/
theorem smooth_series (h : S.Controlled) (hU : IsOpen U) :
    ContDiffOn ℝ ∞ (fun x => ∑' n, S.group n x) U ∧
    (∀ m : ℕ, EqOn (iteratedFDeriv ℝ m (fun x => ∑' n, S.group n x))
      (fun x => ∑' n, iteratedFDeriv ℝ m (S.group n) x) U) ∧
    ∀ K ⊆ U, IsCompact K → ∀ m : ℕ, TendstoUniformlyOn
      (fun N x => ∑ n ∈ Finset.range N, iteratedFDeriv ℝ m (S.group n) x)
      (iteratedFDeriv ℝ m (fun x => ∑' n, S.group n x)) atTop K := by
  have hd := h.derivatives hU
  exact ⟨hd.contDiffOn_tsum hU (h.smooth hU), hd.iteratedFDeriv_tsum hU (h.smooth hU),
    fun _ hs hk => hd.tendstoUniformlyOn_iteratedFDeriv hU (h.smooth hU) hs hk⟩

end Family

end GlobalResolutions.Kernel
