module

public import GlobalResolutions.TwistReindex

@[expose] public section

/-!
# Regrouping the homogeneous expansion by insertion history

The choices of form components for a fixed tuple of block lengths are finite.
The corresponding finite sums have summable derivative sup norms. They retain
the original uniform limits because unions of whole fibers are cofinal among
finite subsets of the individual terms. The fibers may be empty.
-/

open Filter Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.Twist.Normal

open NormalSeries

variable {E A I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] {P : Set E} {total : E → A}
    {α : I → Type*} [∀ i, Fintype (α i)]

/-- Regroup any family into finite sums without changing the total. -/
theorem regroup {term : (Σ i, α i) → E → A} (h : Normal P term total)
    (hP : UniqueDiffOn ℝ P) :
    Normal P (fun i x => ∑ a, term ⟨i, a⟩ x) total := by
  have deriv (m : ℕ) (x : E) (hx : x ∈ P) (i : I) :
      iteratedFDerivWithin ℝ m (fun y => ∑ a, term ⟨i, a⟩ y) P x =
        ∑ a, iteratedFDerivWithin ℝ m (term ⟨i, a⟩) P x :=
    iteratedFDerivWithin_fun_sum_apply (f := fun a => term ⟨i, a⟩) hP hx
      (fun a _ => (h.term_smooth ⟨i, a⟩ x hx).of_le (by simp))
  refine ⟨fun i => ContDiffOn.sum (fun a _ => h.term_smooth ⟨i, a⟩), h.smooth, ?_, ?_⟩
  · intro K hKP hK m
    refine Summable.of_nonneg_of_le (fun i => Real.iSup_nonneg fun _ => norm_nonneg _)
      ?_ (h.summable_sup_norm K hKP hK m).sigma
    intro i
    rw [tsum_fintype]
    refine Real.iSup_le (fun x => ?_)
      (Finset.sum_nonneg fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _)
    rw [deriv m x (hKP x.property) i]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
      norm_derivative_le_sup (h.term_smooth ⟨i, a⟩) hP hKP hK m x x.property)
  · have hi : Tendsto (fun s : Finset I => s.sigma (fun i => (Finset.univ : Finset (α i))))
        atTop atTop := by
      refine tendsto_atTop_finset_of_monotone
        (fun _ _ hst => Finset.sigma_mono hst (fun _ => Finset.Subset.refl _)) ?_
      exact fun j => ⟨{j.1}, by simp⟩
    intro K hKP hK m v hv
    refine (hi.eventually (h.uniform K hKP hK m v hv)).mono ?_
    intro t ht x hx
    specialize ht x hx
    dsimp only at ht
    rw [Finset.sum_sigma] at ht
    simp only [deriv m x (hKP hx)]
    exact ht

end GlobalResolutions.Kernel.Twist.Normal
