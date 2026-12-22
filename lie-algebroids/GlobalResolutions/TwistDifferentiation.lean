module

public import GlobalResolutions.FormEstimates
public import GlobalResolutions.FormWordCorners

@[expose] public section

/-!
# Differentiating the ordered integral on a parameter set with corners

The path samples stay in the closed simplex on a common conull set for
all parameters. On that set the original and extended integrands agree
as functions on the parameter chart, so their derivatives agree there
after restriction.
-/

open Filter MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.FormSeries

open NormalSeries TimeShuffle
open WordCount.Word (extra)
open DerivativeBoundsOn (within_eq_extension)

variable {I L E A : Type*} [Finite I] [Finite L] {deg : L → ℕ} {d k a : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (S : FormSeries I L deg d k a) (f : ∀ i : I ⊕ L, Coefficient E A d (extra deg i))
    {P : Set E}

/-- The within derivatives of each selected integrand are integrable.
Each derivative of the integral is obtained by integrating the derivative
on the original parameter set. -/
theorem integral_derivatives_within (hf : LocalCoefficients P f) (hP : UniqueDiffOn ℝ P)
    {n : ℕ} {w : WordCount.Word L deg (d + 1) k a n}
    (hw : w ∈ S.words n) (m : ℕ) {x : E} (hx : x ∈ P) :
    Integrable (fun t => iteratedFDerivWithin ℝ m (fun y => S.integrand f n w y t) P x)
        (measure (n + w.higher + k) d) ∧
    iteratedFDerivWithin ℝ m (S.integral f n w) P x =
      ∫ t, iteratedFDerivWithin ℝ m (fun y => S.integrand f n w y t) P x
        ∂measure (n + w.higher + k) d := by
  obtain ⟨U, W, g, hU, hPU, hW, hin, hg, he⟩ := hf.extend
  let v := (S.family g hU hg hin).term n w
  have hs : ContDiffOn ℝ ∞ (S.integral g n w) U := by
    rw [S.integral_eq g hU hg hin]
    exact (v.differentiate hU ((S.controlled g hU hg hin hW).localBounds hw)).1
  have hd : (fun t => iteratedFDerivWithin ℝ m (fun y => S.integrand f n w y t) P x)
      =ᵐ[measure (n + w.higher + k) d]
      fun t => iteratedFDeriv ℝ m (fun y => S.integrand g n w y t) x := by
    filter_upwards [S.integrand_ae g hU hg hin n w, v.smooth,
      ae_all_iff.mpr fun i : Fin (n + w.higher + k) => ae_sampleTime_mem d i] with t ha hv ht
    have smooth : ContDiffOn ℝ ∞ (fun y => S.integrand g n w y t) U :=
      hv.congr fun y _ => ha y
    have agree : EqOn (fun y => S.integrand f n w y t) (fun y => S.integrand g n w y t) P := by
      intro y hy
      have hslot (i : Fin (n + w.higher + k)) (j : I ⊕ L) :
          f j (y, slotPath d i t) = g j (y, slotPath d i t) :=
        he j ⟨hy, theta_mem_ordered (ht i).1 (ht i).2⟩
      simp only [integrand, topValue, blockProduct, orderedProduct, block, hslot]
    exact within_eq_extension hU smooth hP hPU agree m hx
  obtain ⟨hi, heq⟩ := S.integral_derivatives g hU hg hin hW hw m (hPU hx)
  refine ⟨hi.congr hd.symm, ?_⟩
  rw [within_eq_extension hU hs hP hPU (S.integral_congr he n w) m hx, heq]
  exact integral_congr_ae hd.symm

end GlobalResolutions.Kernel.FormSeries
