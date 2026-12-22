module

public import GlobalResolutions.FormProducts

@[expose] public section

/-!
# Differentiating and summing the Chen integrals

All conclusions below concern the integrals defined by the full shuffle
formula. Their inputs are the smooth coefficient forms on a neighborhood
of the parameter chart times the closed simplex.
-/

open Filter MeasureTheory Set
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

/-- Every external derivative is Bochner integrable on the joint domain,
and differentiating a selected integral integrates that derivative. -/
theorem integral_derivatives {n : ℕ} {w : WordCount.Word L deg (d + 1) k a n}
    (hw : w ∈ S.words n) (m : ℕ) {x : E} (hx : x ∈ U) :
    Integrable (fun t => iteratedFDeriv ℝ m (fun y => S.integrand f n w y t) x)
        (measure (n + w.higher + k) d) ∧
    iteratedFDeriv ℝ m (S.integral f n w) x =
      ∫ t, iteratedFDeriv ℝ m (fun y => S.integrand f n w y t) x
        ∂measure (n + w.higher + k) d := by
  let v := (S.family f hU hf hin).term n w
  have hb : v.LocalBounds := (S.controlled f hU hf hin hW).localBounds hw
  have he : (fun t => iteratedFDeriv ℝ m (fun y => v.value y t) x) =ᵐ[
      measure (n + w.higher + k) d]
      fun t => iteratedFDeriv ℝ m (fun y => S.integrand f n w y t) x := by
    filter_upwards [S.integrand_ae f hU hf hin n w] with t ht
    exact congrArg (fun g : E → A => iteratedFDeriv ℝ m g x) (funext ht).symm
  constructor
  · obtain ⟨C, hC⟩ := hb _ (singleton_subset_iff.mpr hx) isCompact_singleton m
    have hc : Integrable (fun _ => C) (measure (n + w.higher + k) d) :=
      integrableOn_const (finite_volume _ _).ne
    exact (hc.mono' (v.measurable x hx m)
      (hC.mono fun _ ht => ht x (mem_singleton x))).congr he
  · rw [S.integral_eq f hU hf hin n w]
    exact ((v.differentiate hU hb).2 m x hx).trans (integral_congr_ae he)

/-- The undifferentiated integrand itself is integrable. -/
theorem integrable {n : ℕ} {w : WordCount.Word L deg (d + 1) k a n}
    (hw : w ∈ S.words n) {x : E} (hx : x ∈ U) :
    Integrable (S.integrand f n w x) (measure (n + w.higher + k) d) := by
  have h := (S.integral_derivatives f hU hf hin hW hw 0 hx).1
  apply (continuousMultilinearCurryFin0 ℝ E A).symm.integrable_comp_iff.mp
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply] using h

/-- The factorial estimate (9.9) for any order of external differentiation. -/
theorem factorial_estimate (hKU : K ⊆ U) (hK : IsCompact K) (m : ℕ) :
    ∃ (C : ℝ) (B : ℕ), 0 ≤ C ∧ ∀ n : ℕ,
      (⨆ x : K, ‖iteratedFDeriv ℝ m (S.group f n) x‖) ≤
        C * (1 + (n : ℝ)) ^ B * C ^ n / n.factorial := by
  obtain ⟨C, B, hC, bound⟩ := S.derivatives f hU hf hin hW K hKU hK m
  exact ⟨C, B, hC, fun n => Real.iSup_le (fun x => bound n x x.property)
    (majorant_nonneg hC B n)⟩

/-- Smooth sum, termwise differentiation and compact-uniform convergence of all derivatives. -/
theorem smooth_series :
    ContDiffOn ℝ ∞ (fun x => ∑' n, S.group f n x) U ∧
    (∀ m : ℕ, EqOn (iteratedFDeriv ℝ m (fun x => ∑' n, S.group f n x))
      (fun x => ∑' n, iteratedFDeriv ℝ m (S.group f n) x) U) ∧
    ∀ K ⊆ U, IsCompact K → ∀ m : ℕ, TendstoUniformlyOn
      (fun N x => ∑ n ∈ Finset.range N, iteratedFDeriv ℝ m (S.group f n) x)
      (iteratedFDeriv ℝ m (fun x => ∑' n, S.group f n x)) atTop K := by
  let := Fintype.ofFinite L
  rw [S.group_eq f hU hf hin]
  exact Family.smooth_series (S.controlled f hU hf hin hW) hU

end GlobalResolutions.Kernel.FormSeries
