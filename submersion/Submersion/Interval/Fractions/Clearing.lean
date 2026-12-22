module

public import Submersion.Interval.Fractions.Regular

/-!
# A common scale for a finite rational family

The choice of scale only uses a maximum of the cleared polynomials.
The quantitative data never include a lower bound for a denominator.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Polynomial

variable {ι : Type} [Fintype ι] {a : ℝ} {D : ℕ}

theorem peak [Nonempty ι] (ha : 0 < a) {f : ι → ℝ → ℝ}
    (c : ∀ i, ContinuousOn (f i) (window a)) :
    ∃ i x, x ∈ window a ∧ ∀ j t, t ∈ window a → f j t ≤ f i x := by
  have ne : (window a).Nonempty := ⟨0, neg_nonpos.mpr ha.le, ha.le⟩
  choose u hu ku using fun i ↦ isCompact_Icc.exists_isMaxOn ne (c i)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ f i (u i)) Finset.univ_nonempty
  exact ⟨i, u i, hu i, fun j t ht ↦ (ku j ht).trans (hi j (Finset.mem_univ _))⟩

theorem product_degree (s : Finset ι) {Q : ι → ℝ[X]} (d : ∀ i, (Q i).natDegree ≤ D) :
    (∏ i ∈ s, Q i).natDegree ≤ Fintype.card ι * D := by
  apply (natDegree_prod_le s Q).trans
  have h := Finset.sum_le_card_nsmul s (fun i ↦ (Q i).natDegree) D (fun i _ ↦ d i)
  rw [smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right D (Finset.card_le_univ _))

def clearDegree (ι : Type) [Fintype ι] (D : ℕ) := Fintype.card ι * D + D

theorem clear {f : ι → ℝ → ℝ} (hf : ∀ i, Regular a D (f i)) :
    ∃ (P : ι → ℝ[X]) (Q : ℝ[X]), (∀ i, (P i).natDegree ≤ clearDegree ι D) ∧
      ∀ x ∈ window a, Q.eval x ≠ 0 ∧ ∀ i, (P i).eval x = Q.eval x * f i x := by
  classical
  choose R S r s eq using hf
  refine ⟨fun i ↦ (∏ j ∈ Finset.univ.erase i, S j) * R i, ∏ j, S j,
    fun i ↦ natDegree_mul_le.trans (add_le_add (product_degree _ s) (r i)), ?_⟩
  intro x hx
  constructor
  · rw [eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (eq i x hx).1
  intro i
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), eval_mul, eval_mul, mul_assoc,
    (eq i x hx).2.eq_of_nhds, mul_div_cancel₀ _ (eq i x hx).1]

theorem normalize {f : ι → ℝ → ℝ} (ha : 0 < a) (hf : ∀ i, Regular a D (f i))
    (ne : ∃ i x, x ∈ window a ∧ f i x ≠ 0) :
    ∃ (P : ι → ℝ[X]) (u : ℝ → ℝ) (i : ι) (x : ℝ),
      x ∈ window a ∧ |(P i).eval x| = 1 ∧
      (∀ j, (P j).natDegree ≤ clearDegree ι D) ∧
      ∀ t ∈ window a, ∀ j, |(P j).eval t| ≤ 1 ∧ (P j).eval t = u t * f j t := by
  obtain ⟨j, y, hy, hj⟩ := ne
  have : Nonempty ι := ⟨j⟩
  obtain ⟨Q, S, d, h⟩ := clear hf
  obtain ⟨i, x, hx, b⟩ := peak ha (f := fun j t ↦ |(Q j).eval t|)
    (fun j ↦ (smooth_eval _).continuous.abs.continuousOn)
  let M := |(Q i).eval x|
  have p : 0 < M := by
    apply lt_of_lt_of_le _ (b j y hy)
    rw [(h y hy).2]
    exact abs_pos.mpr (mul_ne_zero (h y hy).1 hj)
  refine ⟨fun j ↦ C M⁻¹ * Q j, fun t ↦ M⁻¹ * S.eval t, i, x, hx, ?_,
    fun j ↦ (natDegree_C_mul_le ..).trans (d j), fun t ht k ↦ ?_⟩
  · rw [eval_mul, eval_C, abs_mul, abs_of_pos (inv_pos.mpr p)]
    exact inv_mul_cancel₀ p.ne'
  rw [eval_mul, eval_C]
  constructor
  · rw [abs_mul, abs_of_pos (inv_pos.mpr p), inv_mul_le_iff₀ p, mul_one]
    exact b k t ht
  rw [(h t ht).2, mul_assoc]

/-- Remove finitely many exceptions from an identity, including possible
exceptions at the endpoints. -/
theorem extend_eq {V : Type} [TopologicalSpace V] [T2Space V]
    {F G : ℝ → V} (ha : 0 < a) {S : Set ℝ} (hs : S.Finite)
    (eq : ∀ t ∈ window a, t ∉ S → F t = G t)
    {x : ℝ} (hx : x ∈ window a) (cf : ContinuousAt F x) (cg : ContinuousAt G x) :
    F x = G x := by
  have dense : Dense Sᶜ := by
    intro y
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hi := Ioo_infinite (show y - ε < y + ε by linarith)
    obtain ⟨z, ⟨l, r⟩, hz⟩ := (hi.sdiff hs).nonempty
    exact ⟨z, hz, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
  have sub : Ioo (-a) a ⊆ closure (window a ∩ Sᶜ) := by
    apply Subset.trans _ (closure_mono (inter_subset_inter
      (Ioo_subset_Icc_self (a := -a) (b := a)) (Subset.refl Sᶜ)))
    exact fun t ht ↦ isOpen_Ioo.inter_closure ⟨ht, dense t⟩
  have mem := closure_minimal sub isClosed_closure
  rw [closure_Ioo (by linarith)] at mem
  have := mem_closure_iff_nhdsWithin_neBot.mp (mem hx)
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[window a ∩ Sᶜ] x)
    cf.continuousWithinAt cg.continuousWithinAt ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using eq t ht.1 ht.2

end Submersion.Interval.Fractions
