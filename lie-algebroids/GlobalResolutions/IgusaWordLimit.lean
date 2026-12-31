module

public import GlobalResolutions.IgusaTop

@[expose] public section

/-!
# Convergence on the original ordered word domain

Each sample uses its own time and the common height variables. The
limit is the original top coefficient, with the original slot derivative
even at inputs where the ambient derivative is defined by convention.
-/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {N d : ℕ} {q : Fin N → ℕ}

/-- Substitute a path family for the clipped path in the ordered top coefficient. -/
def pathTop (p : ℝ × Times d → Times (d + 1)) (f : ∀ i, Coefficient E A d (q i))
    (r : ℕ) (x : E) (w : Times N × Times d) : A :=
  jetTop f r x direction (affineSamples p 0 (sampleTimeL d) w)

theorem pathTop_theta (f : ∀ i, Coefficient E A d (q i)) (r : ℕ) (x : E) :
    pathTop theta f r x = topValue f r x := by
  funext w
  simp only [pathTop, jetTop, affineSamples, Pi.zero_apply, zero_add, sampleTimeL_apply,
    topValue, blockProduct, orderedProduct, block, slotPath]
  rfl

private theorem compact_word_domain (N d : ℕ) : IsCompact (domain N d) :=
  (isCompact_ordered _).prod (isCompact_univ_pi fun _ => isCompact_Icc)

private theorem samples_mem (w : Times N × Times d) (hw : w ∈ domain N d) (i : Fin N) :
    ((0 : Fin N → ℝ × Times d) i + sampleTimeL d i w).2 ∈ cube d := by
  rw [Pi.zero_apply, zero_add]
  exact hw.2

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {f : ∀ i, Coefficient E A d (q i)} (hf : ∀ i, Bar.SmoothForm P (f i))
    (hx : x ∈ P) (r : ℕ)

include hf hx

theorem integrable_pathTop (n : ℕ) :
    Integrable (pathTop (smoothTheta n) f r x) (measure N d) := by
  have : (volume : Measure (Times N × Times d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact (integrableOn_jetTop (μ := volume) hf hx r direction 0 (sampleTimeL d)
    (compact_word_domain N d) samples_mem).1 n

/-- The smoothed integrals converge to the actual signed word integral. -/
theorem tendsto_integral_pathTop [CompleteSpace A] :
    Tendsto (fun n => ∫ w, pathTop (smoothTheta n) f r x w ∂measure N d) atTop
      (𝓝 (∫ w, topValue f r x w ∂measure N d)) := by
  have : (volume : Measure (Times N × Times d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [← pathTop_theta]
  exact tendsto_integral_jetTop hf hx r direction 0 (sampleTimeL d)
    (compact_word_domain N d) samples_mem

end GlobalResolutions.Kernel.TimeShuffle.Raw
