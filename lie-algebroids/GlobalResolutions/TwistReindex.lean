module

public import GlobalResolutions.FormWordProducts

@[expose] public section

/-!
# Normal convergence after a change of word index

For the homogeneous expansion in Lemma 9.5 the index remembers an insertion
history and a choice of form component at each slot. The ordered integral
estimates use a different index, grouped by the number of connections.
A bijection preserves the full net of finite partial sums, even if different
histories have the same value.
-/

open Filter Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.Twist

open NormalSeries
open WordCount.Word (extra)

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

section Series

variable {J J' : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Smooth terms and sum, with compact summability of the derivative sup norms
and uniform convergence of all finite partial sums to the indicated derivatives. -/
structure Normal (P : Set E) (term : J → E → A) (total : E → A) : Prop where
  term_smooth : ∀ j, ContDiffOn ℝ ∞ (term j) P
  smooth : ContDiffOn ℝ ∞ total P
  summable_sup_norm : ∀ K ⊆ P, IsCompact K → ∀ m : ℕ, Summable fun j =>
    ⨆ x : K, ‖iteratedFDerivWithin ℝ m (term j) P x‖
  uniform : ∀ K ⊆ P, IsCompact K → ∀ m : ℕ, TendstoUniformlyOn
    (fun s : Finset J => fun x => ∑ j ∈ s, iteratedFDerivWithin ℝ m (term j) P x)
    (iteratedFDerivWithin ℝ m total P) atTop K

namespace Normal

variable {term : J → E → A} {total : E → A} (h : Normal P term total) {x : E}

include h

theorem hasSum_derivative (hx : x ∈ P) (m : ℕ) :
    HasSum (fun j => iteratedFDerivWithin ℝ m (term j) P x)
      (iteratedFDerivWithin ℝ m total P x) :=
  (h.uniform _ (singleton_subset_iff.mpr hx) isCompact_singleton m).tendsto_at (mem_singleton x)

theorem derivative_sum (m : ℕ) :
    EqOn (iteratedFDerivWithin ℝ m total P)
      (fun y => ∑' j, iteratedFDerivWithin ℝ m (term j) P y) P :=
  fun _ hx => (h.hasSum_derivative hx m).tsum_eq.symm

theorem hasSum (hx : x ∈ P) : HasSum (fun j => term j x) (total x) :=
  (continuousMultilinearCurryFin0 ℝ E A).toContinuousLinearEquiv.hasSum'.mpr
    (h.hasSum_derivative hx 0)

theorem summable (hx : x ∈ P) : Summable (fun j => term j x) :=
  (h.hasSum hx).summable

theorem eqOn_tsum : EqOn total (fun x => ∑' j, term j x) P :=
  fun _ hx => (h.hasSum hx).tsum_eq.symm

/-- Only the value of the sum on the parameter set affects the conclusion. -/
theorem congr_total {v : E → A} (hv : EqOn total v P) : Normal P term v :=
  ⟨h.term_smooth, h.smooth.congr hv.symm, h.summable_sup_norm, fun K hKP hK m =>
    (h.uniform K hKP hK m).congr_right ((hv.iteratedFDerivWithin m).mono hKP)⟩

/-- Partial sums over arbitrary finite sets are transported by taking their images. -/
theorem reindex (e : J' ≃ J) (u : J' → E → A) (hu : ∀ j, u j = term (e j)) :
    Normal P u total := by
  classical
  refine ⟨fun j => (hu j).symm ▸ h.term_smooth (e j), h.smooth, ?_, ?_⟩
  · intro K hKP hK m
    refine (e.summable_iff.mpr (h.summable_sup_norm K hKP hK m)).congr ?_
    intro j
    rw [hu]
    rfl
  · intro K hKP hK m v hv
    have hi : Tendsto (Finset.image e) atTop atTop :=
      tendsto_finset_image_atTop_atTop e.symm.left_inv
    refine (hi.eventually (h.uniform K hKP hK m v hv)).mono ?_
    intro s hs y hy
    specialize hs y hy
    dsimp only at hs
    rw [Finset.sum_image e.injective.injOn] at hs
    simp only [hu]
    exact hs

end Normal

end Series

variable {I L H : Type*} [Finite I] [Finite L]
    {deg : L → ℕ} {d k a : ℕ}
    [FiniteDimensional ℝ E] [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (S : FormSeries I L deg d k a) (f : ∀ i : I ⊕ L, Coefficient E A d (extra deg i))
    (hf : LocalCoefficients P f)

include hf

/-- Transfer the signed integrals to any exact enumeration by homogeneous words. -/
theorem normal_of_equiv (hP : UniqueDiffOn ℝ P)
    (e : H ≃ Σ n, ↥(S.words n)) (term : H → E → A) (ht : ∀ j, term j = S.selected f (e j)) :
    Normal P term (fun x => ∑' n, S.group f n x) := by
  have hw := S.word_series_within f hf hP
  have hn : Normal P (S.selected f) (fun x => ∑' n, S.group f n x) :=
    ⟨S.integral_smooth_within f hf, (S.smooth_series_within f hf hP).1, hw.1, hw.2.2⟩
  exact hn.reindex e term ht

end GlobalResolutions.Kernel.Twist
