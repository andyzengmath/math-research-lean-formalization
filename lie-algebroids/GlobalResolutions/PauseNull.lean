module

public import GlobalResolutions.PauseMap

@[expose] public section

/-!
# Exceptional coordinates in the pause comparison

A fixed time, including either end of the pause, cuts out a null
set. The same holds for either endpoint of any free height.
-/

open Set MeasureTheory

namespace GlobalResolutions.Kernel.Pause

variable {m : ℕ}

theorem measurableSet_active (N : ℕ) (j : Fin (m + 1)) : MeasurableSet (active N j) := by
  have hm : MeasurableSet (moving j) := by
    rw [moving, ofPred_or]
    exact (measurableSet_lt measurable_id measurable_const).union
      (measurableSet_lt measurable_const measurable_id)
  rw [active, ofPred_and, ofPred_forall]
  exact ((measurable_ordered N).prod (measurable_cube m)).inter
    (MeasurableSet.iInter fun i => hm.preimage ((measurable_pi_apply i).comp measurable_fst))

private theorem ae_coordinates_ne (d : ℕ) (c : ℝ) :
    ∀ᵐ t : Times d ∂volume, ∀ i, t i ≠ c :=
  ae_all_iff.mpr fun i => Measure.ae_eval_ne (fun _ : Fin d => (volume : Measure ℝ)) i c

theorem ae_times_ne (N m : ℕ) (c : ℝ) :
    ∀ᵐ w : Times N × Times m ∂volume, ∀ i, w.1 i ≠ c :=
  Measure.quasiMeasurePreserving_fst.ae (ae_coordinates_ne N c)

theorem ae_off_seams (N : ℕ) (j : Fin (m + 1)) :
    ∀ᵐ w ∂measure N m, ∀ i, w.1 i ≠ start j ∧ w.1 i ≠ stop j := by
  apply ae_restrict_of_ae
  filter_upwards [ae_times_ne N m (start j), ae_times_ne N m (stop j)] with w hs ht
  exact fun i => ⟨hs i, ht i⟩

theorem ae_heights (N m : ℕ) :
    ∀ᵐ w ∂measure N m, ∀ k, w.2 k ∈ Ioo (0 : ℝ) 1 := by
  have h : ∀ᵐ w : Times N × Times m ∂volume, (∀ k, w.2 k ≠ 0) ∧ (∀ k, w.2 k ≠ 1) :=
    Measure.quasiMeasurePreserving_snd.ae ((ae_coordinates_ne m 0).and (ae_coordinates_ne m 1))
  filter_upwards [ae_restrict_mem ((measurable_ordered N).prod (measurable_cube m)),
    ae_restrict_of_ae h] with w hw hn
  intro k
  have hk := hw.2 k (mem_univ _)
  exact ⟨lt_of_le_of_ne hk.1 (hn.1 k).symm, lt_of_le_of_ne hk.2 (hn.2 k)⟩

end GlobalResolutions.Kernel.Pause
