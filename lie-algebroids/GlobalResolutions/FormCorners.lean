module

public import GlobalResolutions.FormProducts
public import GlobalResolutions.CoefficientExtension
public import GlobalResolutions.SeriesRestriction

@[expose] public section

/-!
# Smooth extensions of the integrated groups

Smoothness up to the faces means that each coefficient has smooth local
ambient extensions. Gluing on the parameter-simplex product and applying
the tube lemma gives one open parameter set for all lengths and orders.
-/

open Filter MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel

open NormalSeries TimeShuffle
open WordCount.Word (extra)

variable {I L E A : Type*} {deg : L → ℕ} {d k a : ℕ} {P : Set E}
    [NormedRing A] [NormedAlgebra ℝ A]

/-- Only the coefficient values on the product with the closed simplex matter. -/
theorem FormSeries.integral_congr (S : FormSeries I L deg d k a)
    {f g : ∀ i : I ⊕ L, Coefficient E A d (extra deg i)}
    (h : ∀ i, EqOn (f i) (g i) (P ×ˢ ordered (d + 1)))
    (n : ℕ) (w : WordCount.Word L deg (d + 1) k a n) :
    EqOn (S.integral f n w) (S.integral g n w) P := by
  intro x hx
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr fun i : Fin (n + w.higher + k) => ae_sampleTime_mem d i] with t ht
  have he (i : Fin (n + w.higher + k)) (j : I ⊕ L) :
      f j (x, slotPath d i t) = g j (x, slotPath d i t) :=
    h j ⟨hx, theta_mem_ordered (ht i).1 (ht i).2⟩
  simp only [FormSeries.integrand, topValue, blockProduct, orderedProduct, block, he]

theorem FormSeries.group_congr (S : FormSeries I L deg d k a)
    {f g : ∀ i : I ⊕ L, Coefficient E A d (extra deg i)}
    (h : ∀ i, EqOn (f i) (g i) (P ×ˢ ordered (d + 1))) (n : ℕ) :
    EqOn (S.group f n) (S.group g n) P :=
  fun _ hx => Finset.sum_congr rfl fun w _ => S.integral_congr h n w hx

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {r : I → ℕ}

/-- Local joint smoothness up to the parameter and simplex faces. -/
def LocalCoefficients (P : Set E) (f : ∀ i, Coefficient E A d (r i)) : Prop :=
  ∀ i, ∀ y ∈ P ×ˢ ordered (d + 1),
    ∃ (V : Set (E × Times (d + 1))) (g : Coefficient E A d (r i)),
      IsOpen V ∧ y ∈ V ∧ ContDiffOn ℝ ∞ g V ∧ EqOn (f i) g ((P ×ˢ ordered (d + 1)) ∩ V)

variable [FiniteDimensional ℝ E] [Finite I]

/-- All letters admit extensions on the same open domains. -/
theorem LocalCoefficients.extend {f : ∀ i, Coefficient E A d (r i)}
    (h : LocalCoefficients P f) :
    ∃ (U : Set E) (W : Set (E × Times (d + 1))) (g : ∀ i, Coefficient E A d (r i)),
      IsOpen U ∧ P ⊆ U ∧ IsOpen W ∧ U ×ˢ ordered (d + 1) ⊆ W ∧
      (∀ i, ContDiffOn ℝ ∞ (g i) W) ∧ ∀ i, EqOn (f i) (g i) (P ×ˢ ordered (d + 1)) := by
  choose V g ho hin hg he using fun i => glue_extensions (h i)
  let W := ⋂ i, V i
  have hW : IsOpen W := isOpen_iInter_of_finite ho
  let U := {x : E | ∀ z ∈ ordered (d + 1), (x, z) ∈ W}
  have hU : IsOpen U := by
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    have hb : {x} ×ˢ ordered (d + 1) ⊆ W := by
      rintro ⟨y, z⟩ ⟨hy, hz⟩
      obtain rfl : y = x := hy
      exact hx z hz
    obtain ⟨u, v, hu, _, hxu, hv, huv⟩ :=
      generalized_tube_lemma isCompact_singleton (isCompact_ordered _) hW hb
    exact ⟨u, fun _ h _ hz => huv ⟨h, hv hz⟩, hu, hxu (mem_singleton x)⟩
  exact ⟨U, W, g, hU, fun _ hx _ hz => mem_iInter.mpr fun i => hin i ⟨hx, hz⟩,
    hW, fun _ h => h.1 _ h.2, fun i => (hg i).mono (iInter_subset V i), he⟩

namespace FormSeries

variable [Finite L] [CompleteSpace A]
    (S : FormSeries I L deg d k a) (f : ∀ i : I ⊕ L, Coefficient E A d (extra deg i))
    (h : LocalCoefficients P f)

include h

/-- Extensions with compact-local factorial bounds at every derivative order. -/
theorem extend_groups :
    ∃ (U : Set E) (g : ℕ → E → A), IsOpen U ∧ P ⊆ U ∧
      (∀ n, ContDiffOn ℝ ∞ (g n) U) ∧ DerivativeBoundsOn g U ∧ ∀ n, EqOn (S.group f n) (g n) P := by
  obtain ⟨U, W, g, hU, hP, hW, hin, hg, he⟩ := h.extend
  exact ⟨U, S.group g, hU, hP, S.smooth g hU hg hin hW, S.derivatives g hU hg hin hW,
    S.group_congr he⟩

/-- The sum extends smoothly to an open neighborhood of the parameter set. -/
theorem extend_sum :
    ∃ (U : Set E) (g : E → A), IsOpen U ∧ P ⊆ U ∧
      ContDiffOn ℝ ∞ g U ∧ EqOn (fun x => ∑' n, S.group f n x) g P := by
  obtain ⟨U, g, hU, hP, hg, b, he⟩ := S.extend_groups f h
  exact ⟨U, fun x => ∑' n, g n x, hU, hP, b.contDiffOn_tsum hU hg,
    fun _ hx => tsum_congr fun n => he n hx⟩

/-- The supremum in (9.9) with derivatives taken within the parameter set. -/
theorem factorial_estimate_within (hP : UniqueDiffOn ℝ P) {K : Set E} (hKP : K ⊆ P)
    (hK : IsCompact K) (m : ℕ) :
    ∃ (C : ℝ) (B : ℕ), 0 ≤ C ∧ ∀ n : ℕ,
      (⨆ x : K, ‖iteratedFDerivWithin ℝ m (S.group f n) P x‖) ≤
        C * (1 + (n : ℝ)) ^ B * C ^ n / n.factorial := by
  obtain ⟨U, g, hU, hPU, hg, b, he⟩ := S.extend_groups f h
  obtain ⟨C, B, hC, bound⟩ := b.restrict_factorial hU hg hP hPU he hKP hK m
  exact ⟨C, B, hC, fun n => Real.iSup_le (fun x => bound n x x.property)
    (majorant_nonneg hC B n)⟩

/-- Normal convergence and termwise differentiation up to the corners. -/
theorem smooth_series_within (hP : UniqueDiffOn ℝ P) :
    ContDiffOn ℝ ∞ (fun x => ∑' n, S.group f n x) P ∧
    (∀ m : ℕ, EqOn (iteratedFDerivWithin ℝ m (fun x => ∑' n, S.group f n x) P)
      (fun x => ∑' n, iteratedFDerivWithin ℝ m (S.group f n) P x) P) ∧
    ∀ K ⊆ P, IsCompact K → ∀ m : ℕ, TendstoUniformlyOn
      (fun N x => ∑ n ∈ Finset.range N, iteratedFDerivWithin ℝ m (S.group f n) P x)
      (iteratedFDerivWithin ℝ m (fun x => ∑' n, S.group f n x) P) atTop K := by
  obtain ⟨U, g, hU, hPU, hg, b, he⟩ := S.extend_groups f h
  exact b.smooth_series_restrict hU hg hP hPU he

end FormSeries

end GlobalResolutions.Kernel
