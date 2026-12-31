module

public import GlobalResolutions.OrderedStokes
public import GlobalResolutions.StokesShuffle

@[expose] public section

/-!
# Regularity of the word on the time and height box

Use one fewer direction than the dimension of the integration domain.
The joint smooth extensions of the letters suffice up to the corners.
-/

open Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin N → ℕ}

/-- The regularized word evaluated on one fewer vector than the ambient dimension. -/
def smoothWord (l : ℕ) (f : ∀ i, Coefficient E A (m + 1) (q i)) (r : ℕ) (x : E)
    (w : Times N × Times (m + 1)) (v : Fin (N + m) → Times N × Times (m + 1)) : A :=
  jetTop f r x (v ∘ finSumFinEquiv) (affineSamples (smoothTheta l) 0 (sampleTimeL (m + 1)) w)

theorem adds_smoothWord (l : ℕ) (f : ∀ i, Coefficient E A (m + 1) (q i))
    (r : ℕ) (x : E) (w : Times N × Times (m + 1)) :
    Stokes.Adds (smoothWord l f r x w) :=
  fun v k a b => jetTop_update_add_fin (m := m) f r x v k a b _

private theorem contDiff_jets (N d l : ℕ) :
    ContDiff ℝ ∞ (affineSamples (ι := Fin N) (smoothTheta l) 0 (sampleTimeL d)) := by
  refine contDiff_pi.mpr fun i => ?_
  have h := (contDiff_smoothTheta d l).comp
    ((contDiff_const (c := (0 : ℝ × Times d))).add (sampleTimeL d i).contDiff)
  exact h.prodMk (h.fderiv_right (by simp))

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {f : ∀ i, Coefficient E A (m + 1) (q i)} (hf : ∀ i, Bar.SmoothForm P (f i))
    (hx : x ∈ P) (r l : ℕ)

include hf hx

/-- With the external parameter fixed, all the times can vary independently. -/
theorem contDiffOn_smoothWord (v : Fin (N + m) → Times N × Times (m + 1)) :
    ContDiffOn ℝ ∞ (fun w => smoothWord l f r x w v) (cube N ×ˢ cube (m + 1)) := by
  refine (contDiffOn_jetTop hf hx r (v ∘ finSumFinEquiv)).comp
    (contDiff_jets N (m + 1) l).contDiffOn ?_
  intro w hw i
  simp only [affineSamples, Pi.zero_apply, zero_add, sampleTimeL_apply, sampleTime]
  exact smoothTheta_mem_ordered _ _ hw.2

theorem integrable_smoothWord_derivative :
    Integrable (Stokes.coordinateDerivative (smoothWord l f r x)) (measure N (m + 1)) :=
  Stokes.integrable_coordinateDerivative
    (fun v => (contDiffOn_smoothWord hf hx r l v).of_le (by simp))

end GlobalResolutions.Kernel.TimeShuffle.Raw
