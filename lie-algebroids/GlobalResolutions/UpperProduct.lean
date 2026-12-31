module

public import GlobalResolutions.PauseNull

@[expose] public section

/-!
# Product domains for an upper height face

Each tuple has its own ordered times and cube. All coordinates
lie strictly between zero and one almost everywhere.
-/

open Set MeasureTheory

namespace GlobalResolutions.Kernel.Upper

theorem prod_measure (l r a b : ℕ) :
    (measure l a).prod (measure r b) = volume.restrict (domain l a ×ˢ domain r b) :=
  Measure.prod_restrict _ _

theorem ae_open_box (N d : ℕ) :
    ∀ᵐ w ∂measure N d, (∀ i, w.1 i ∈ Ioo (0 : ℝ) 1) ∧ (∀ j, w.2 j ∈ Ioo (0 : ℝ) 1) := by
  filter_upwards [ae_restrict_mem ((measurable_ordered N).prod (measurable_cube d)),
    ae_restrict_of_ae (Pause.ae_times_ne N d 0), ae_restrict_of_ae (Pause.ae_times_ne N d 1),
    Pause.ae_heights N d] with w hw h₀ h₁ hz
  refine ⟨fun i => ?_, hz⟩
  have hi := hw.1.1 i (mem_univ _)
  exact ⟨lt_of_le_of_ne hi.1 (h₀ i).symm, lt_of_le_of_ne hi.2 (h₁ i)⟩

theorem ae_interior (l r a b : ℕ) :
    ∀ᵐ w ∂(measure l a).prod (measure r b),
      ((∀ i, w.1.1 i ∈ Ioo (0 : ℝ) 1) ∧ (∀ j, w.1.2 j ∈ Ioo (0 : ℝ) 1)) ∧
      ((∀ i, w.2.1 i ∈ Ioo (0 : ℝ) 1) ∧ (∀ j, w.2.2 j ∈ Ioo (0 : ℝ) 1)) :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_open_box l a)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_open_box r b))

end GlobalResolutions.Kernel.Upper
