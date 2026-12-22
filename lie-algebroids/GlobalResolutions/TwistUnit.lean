module

public import GlobalResolutions.TwistReindex

@[expose] public section

/-!
# The empty word, the identity edge and vertex terms

The object series starts at length one. Discard its zero entry at length
zero before adjoining the identity edge. Both operations preserve normal
convergence over arbitrary finite partial sums.
-/

open Filter Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.Twist.Normal

variable {E A J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] {P : Set E}

/-- An output with no contributing words. -/
theorem zero : Normal P (0 : J → E → A) 0 := by
  refine ⟨fun _ => contDiffOn_const, contDiffOn_const, ?_, ?_⟩
  · intro K _ _ m
    simpa only [Pi.zero_apply, iteratedFDerivWithin_zero, norm_zero, Real.iSup_const_zero] using
      (summable_zero : Summable (fun _ : J => (0 : ℝ)))
  · intro K _ _ m
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => Eventually.of_forall ?_
    intro s x _
    simpa only [Pi.zero_apply, iteratedFDerivWithin_zero, Finset.sum_const_zero, dist_self]

/-- A vertex evaluation can survive at a single index in an infinite family. -/
theorem single {term : J → E → A} (j : J) (u : E → A) (hu : ContDiffOn ℝ ∞ u P)
    (hj : term j = u) (hz : ∀ i, i ≠ j → term i = 0) : Normal P term u := by
  refine ⟨?_, hu, ?_, ?_⟩
  · intro i
    by_cases hi : i = j
    · rwa [hi, hj]
    · rw [hz i hi]
      exact contDiffOn_const
  · intro K _ _ m
    refine summable_of_ne_finset_zero (s := {j}) fun i hi => ?_
    simp [hz i (by simpa using hi), iteratedFDerivWithin_zero]
  · intro K _ _ m
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [eventually_ge_atTop ({j} : Finset J)] with s hs x _
    rw [Finset.sum_eq_single_of_mem j (Finset.singleton_subset_iff.mp hs) ?_, hj, dist_self]
    · exact hε
    · intro i _ hi
      rw [hz i hi, iteratedFDerivWithin_zero, Pi.zero_apply]

variable {term : ℕ → E → A} {total : E → A}

/-- Remove the excluded empty word at length zero. -/
theorem tail (h : Normal P term total) (hz : term 0 = 0) :
    Normal P (fun n => term (n + 1)) total := by
  refine ⟨fun _ => h.term_smooth _, h.smooth, ?_, ?_⟩
  · intro K hKP hK m
    exact (summable_nat_add_iff 1).mpr (h.summable_sup_norm K hKP hK m)
  · have hi : Tendsto (fun s : Finset ℕ => insert 0 (s.image Nat.succ)) atTop atTop := by
      refine tendsto_atTop_finset_of_monotone
        (fun _ _ hst => Finset.insert_subset_insert 0 (Finset.image_mono Nat.succ hst)) ?_
      rintro (_ | n)
      · exact ⟨∅, by simp⟩
      · exact ⟨{n}, by simp⟩
    intro K hKP hK m v hv
    refine (hi.eventually (h.uniform K hKP hK m v hv)).mono ?_
    intro s hs x hx
    specialize hs x hx
    dsimp only at hs
    rw [Finset.sum_insert (by simp), hz, iteratedFDerivWithin_zero, Pi.zero_apply, zero_add,
      Finset.sum_image Nat.succ_injective.injOn] at hs
    exact hs

private theorem sum_zero_succ {B : Type*} [AddCommMonoid B] (s : Finset ℕ) (hs : 0 ∈ s)
    (f : ℕ → B) : ∑ n ∈ s, f n =
      f 0 + ∑ n ∈ s.preimage Nat.succ Nat.succ_injective.injOn, f (n + 1) := by
  have he : insert 0 ((s.preimage Nat.succ Nat.succ_injective.injOn).image Nat.succ) = s := by
    ext n
    cases n <;> simp [hs]
  conv_lhs => rw [← he]
  rw [Finset.sum_insert (by simp), Finset.sum_image Nat.succ_injective.injOn]

/-- Adjoin a smooth term at length zero, in particular the unit on every edge. -/
theorem cons (h : Normal P term total) (hP : UniqueDiffOn ℝ P) (u : E → A)
    (hu : ContDiffOn ℝ ∞ u P) :
    Normal P (fun n => Nat.casesOn (motive := fun _ => E → A) n u term)
      (fun x => u x + total x) := by
  refine ⟨?_, hu.add h.smooth, ?_, ?_⟩
  · rintro (_ | n)
    · exact hu
    · exact h.term_smooth n
  · intro K hKP hK m
    rw [← summable_nat_add_iff 1]
    exact h.summable_sup_norm K hKP hK m
  · intro K hKP hK m
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    have hi := tendsto_finset_preimage_atTop_atTop Nat.succ_injective
    have ht := Metric.tendstoUniformlyOn_iff.mp (h.uniform K hKP hK m) ε hε
    filter_upwards [hi.eventually ht, eventually_ge_atTop ({0} : Finset ℕ)] with s hs h0 x hx
    have hD := fun_iteratedFDerivWithin_add_apply (i := m)
      ((hu x (hKP hx)).of_le (by simp)) ((h.smooth x (hKP hx)).of_le (by simp)) hP (hKP hx)
    rw [sum_zero_succ s (Finset.singleton_subset_iff.mp h0), hD]
    exact (dist_add_left _ _ _).trans_lt (hs x hx)

end GlobalResolutions.Kernel.Twist.Normal
