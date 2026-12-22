module

public import GlobalResolutions.IgusaDifferential
public import GlobalResolutions.SlotSampling

@[expose] public section

/-!
# The differential of a sampled path

Slot `i` sees only time `t_i` and the shared cube coordinates. The chain
rule holds simultaneously in every slot away from one null set for the
restricted measure of the word.
-/

open MeasureTheory

noncomputable section

namespace GlobalResolutions.Kernel

variable {N d : ℕ}

def sampleTimeL (d : ℕ) (i : Fin N) : (Times N × Times d) →L[ℝ] (ℝ × Times d) :=
  ((ContinuousLinearMap.proj i : Times N →L[ℝ] ℝ).comp
    (ContinuousLinearMap.fst ℝ (Times N) (Times d))).prod
      (ContinuousLinearMap.snd ℝ (Times N) (Times d))

@[simp] theorem sampleTimeL_apply (d : ℕ) (i : Fin N) (w : Times N × Times d) :
    sampleTimeL d i w = sampleTime d i w := rfl

def slotPath (d : ℕ) (i : Fin N) (w : Times N × Times d) : Times (d + 1) :=
  theta (sampleTime d i w)

theorem hasFDerivAt_slotPath {i : Fin N} {w : Times N × Times d}
    (h : DifferentiableAt ℝ theta (sampleTime d i w)) :
    HasFDerivAt (slotPath d i) ((fderiv ℝ theta (sampleTime d i w)).comp (sampleTimeL d i)) w :=
  h.hasFDerivAt.comp w (sampleTimeL d i).hasFDerivAt

theorem ae_slotPath (N d : ℕ) :
    ∀ᵐ w ∂measure N d, ∀ i : Fin N,
      DifferentiableAt ℝ (theta (d := d)) (sampleTime d i w) ∧
      DifferentiableAt ℝ (slotPath d i) w ∧
      ∀ v : Times N × Times d, fderiv ℝ (slotPath d i) w v =
        fderiv ℝ theta (sampleTime d i w) (v.1 i, v.2) := by
  obtain ⟨_, hs⟩ := theta_fderiv_finite d
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [ae_sampleTime d i hs] with w hw
  have h := hasFDerivAt_slotPath hw.1
  refine ⟨hw.1, h.differentiableAt, fun v => ?_⟩
  rw [h.fderiv]
  rfl

/-- A pure time direction can contribute only in its own slot. -/
theorem ae_slotPath_time (N d : ℕ) :
    ∀ᵐ w ∂measure N d, ∀ i : Fin N,
      fderiv ℝ (slotPath d i) w (Pi.single i 1, 0) =
        fderiv ℝ theta (sampleTime d i w) (1, 0) ∧
      ∀ j : Fin N, j ≠ i → fderiv ℝ (slotPath d i) w (Pi.single j 1, 0) = 0 := by
  filter_upwards [ae_slotPath N d] with w hw
  intro i
  have h := (hw i).2.2
  constructor
  · simpa using h (Pi.single i 1, 0)
  · intro j hji
    simp only [h, Pi.single_eq_of_ne hji.symm]
    exact map_zero _

end GlobalResolutions.Kernel
