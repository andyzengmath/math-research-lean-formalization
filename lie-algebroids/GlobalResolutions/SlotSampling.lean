module

public import GlobalResolutions.KernelIntegral

@[expose] public section

/-!
# Evaluating a path at an ordered time

Each slot samples one time coordinate and all the shared cube coordinates.
A volume-null exceptional set for this pair pulls back to a null set for
the restricted measure of the whole word.
-/

open MeasureTheory Set

noncomputable section

namespace GlobalResolutions.Kernel

variable {N : ℕ}

def sampleTime (d : ℕ) (i : Fin N) (w : Times N × Times d) : ℝ × Times d :=
  (w.1 i, w.2)

theorem quasiMeasurePreserving_sampleTime (d : ℕ) (i : Fin N) :
    QuasiMeasurePreserving (sampleTime d i) (measure N d) volume := by
  have he : QuasiMeasurePreserving (fun t : Times N => t i) volume volume :=
    Measure.quasiMeasurePreserving_eval (fun _ : Fin N => (volume : Measure ℝ)) i
  exact (he.prodMap (QuasiMeasurePreserving.id (volume : Measure (Times d)))).mono_left
    Measure.absolutelyContinuous_restrict

theorem ae_sampleTime (d : ℕ) (i : Fin N) {p : ℝ × Times d → Prop} (h : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ w ∂measure N d, p (sampleTime d i w) :=
  (quasiMeasurePreserving_sampleTime d i).ae h

theorem ae_sampleTime_mem (d : ℕ) (i : Fin N) :
    ∀ᵐ w ∂measure N d, (sampleTime d i w).1 ∈ Icc (0 : ℝ) 1 ∧ (sampleTime d i w).2 ∈ cube d := by
  filter_upwards [ae_restrict_mem ((measurable_ordered N).prod (measurable_cube d))] with w hw
  exact ⟨hw.1.1 i (mem_univ i), hw.2⟩

end GlobalResolutions.Kernel
