module

public import Submersion.Factorization.Compression.Comparison
public import Submersion.Interval.Assembly.Norms
public import Submersion.Factorization.FiniteOrder

/-!
# Relating matrix, operator and Frobenius norms near the flat point
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Compression

open Submersion.Interval Interval.Local.Rational GramJets

variable {p k : ℕ} {G : ℝ → Op p} {C : ℝ → Mat p k} {I : Set ℝ}

theorem entry_sq (M : Mat p k) (i : Fin p) (j : Fin k) :
    ‖M i j‖^2 ≤ GramJets.gram M i i := by
  rw [Real.norm_eq_abs, sq_abs]
  simp only [GramJets.gram, ← sq]
  exact Finset.single_le_sum (f := fun j ↦ (M i j)^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)

theorem norm_frobenius (M : Mat p k) : ‖M‖ ≤ frobenius M := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro j
  apply Real.le_sqrt_of_sq_le
  refine (entry_sq M i j).trans ?_
  simp only [GramJets.gram, ← sq]
  exact Finset.single_le_sum (f := fun i ↦ ∑ j, (M i j)^2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

theorem norm_frobenius_bound {l : ℕ} {A : Mat p l} {B : Mat p k} (h : frobenius A ≤ frobenius B) :
    ‖A‖ ≤ √((p:ℝ)*k) * ‖B‖ :=
  ((norm_frobenius A).trans h).trans (Assembly.frobenius_bound (norm_nonneg B) le_rfl)

theorem norm_bound {M : Mat p k} {T : Op p} (e : GramJets.gram M = entries T) :
    ‖M‖ ≤ √‖T‖ := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j ↦ ?_
  apply Real.le_sqrt_of_sq_le
  exact (entry_sq _ i j).trans (by rw [e]; exact (le_abs_self _).trans (entry_le T i i))

theorem gram_rapid (g : PositiveCurve I G)
    (e : ∀ x ∈ I, GramJets.gram (C x) = entries (G x)) : Rapid C := by
  intro N
  filter_upwards [g.op.mem_nhds g.mem, g.rapid (N*2)] with t ht h
  rw [pow_mul] at h
  exact (norm_bound (e t ht)).trans ((Real.sqrt_le_sqrt h).trans_eq
    (Real.sqrt_sq (by positivity)))

theorem continuous_gram_rapid (g : PositiveCurve I G) (c : ContinuousAt C 0)
    (e : ∀ x ∈ I \ {0}, GramJets.gram (C x) = entries (G x)) : Rapid C := by
  have h : ∀ᶠ t in 𝓝[≠] (0:ℝ), ‖C t‖ ≤ √‖G t‖ := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (g.op.eventually_mem g.mem), self_mem_nhdsWithin] with t ht ne
    exact norm_bound (e _ ⟨ht,ne⟩)
  have z := le_of_tendsto_of_tendsto
    (c.norm.tendsto.mono_left nhdsWithin_le_nhds)
    ((g.rapid.hasDerivAt.continuousAt.norm.sqrt).tendsto.mono_left nhdsWithin_le_nhds) h
  have zero : C 0 = 0 := by simpa [g.rapid.zero] using z
  apply gram_rapid g
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    funext i j
    simp [zero, g.rapid.zero, GramJets.gram, entries]
  exact e x ⟨hx,hx0⟩

theorem rapid_frobenius (h : Rapid C) : Rapid (fun t ↦ frobenius (C t)) := by
  apply rapid_iff.mpr
  intro N
  apply Asymptotics.IsBigO.trans _ (rapid_iff.mp h N)
  apply Asymptotics.IsBigO.of_bound (√((p:ℝ)*k))
  filter_upwards with t
  rw [Real.norm_of_nonneg (show 0 ≤ frobenius (C t) from Real.sqrt_nonneg _)]
  exact Assembly.frobenius_bound (norm_nonneg _) le_rfl

end Submersion.Factorization.Compression
