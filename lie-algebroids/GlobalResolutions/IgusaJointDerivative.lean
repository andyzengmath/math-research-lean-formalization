module

public import GlobalResolutions.IgusaDescent

@[expose] public section

/-!
# Differentiating the joint displacement

A one-sided displacement suffices at the simultaneous differentiability
points of the sampled paths. The exceptional set is independent of the
forms, the chosen deletion and the external parameter.
-/

open Filter MeasureTheory Topology

namespace GlobalResolutions.Kernel

open TimeShuffle

namespace Igusa

/-- At a differentiability point it suffices to test negative increments. -/
theorem fderiv_eq_zero_of_eventually_const_left
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {w : E}
    (hf : DifferentiableAt ℝ f w) (v : E)
    (h : ∀ᶠ s : ℝ in 𝓝[<] 0, f (w + s • v) = f w) :
    fderiv ℝ f w v = 0 := by
  have hl : HasDerivAt (fun s : ℝ => w + s • v) v 0 := by
    have hg := (hasDerivAt_const (0 : ℝ) w).add ((hasDerivAt_id' (0 : ℝ)).smul_const v)
    rw [one_smul, zero_add] at hg
    exact hg
  have hd : HasDerivAt (fun s : ℝ => f (w + s • v)) (fderiv ℝ f w v) 0 := by
    have hfw : HasFDerivAt f (fderiv ℝ f w) (w + (0 : ℝ) • v) := by
      simpa using hf.hasFDerivAt
    exact hfw.comp_hasDerivAt (0 : ℝ) hl
  have hc : HasDerivWithinAt (fun s : ℝ => f (w + s • v)) 0 (Set.Iio 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (f w)).hasDerivWithinAt.congr_of_eventuallyEq h (by simp)
  exact (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0)).symm.trans
    (hc.derivWithin (uniqueDiffWithinAt_Iio 0))

end Igusa

variable {N d : ℕ} {w : Times N × Times d}

theorem TimeShuffle.direction_ne_zero (b : Fin N ⊕ Fin d) : direction b ≠ 0 := by
  cases b with
  | inl i =>
    intro he
    have h := congrArg (fun v : Times N × Times d => v.1 i) he
    simp [direction] at h
  | inr j =>
    intro he
    have h := congrArg (fun v : Times N × Times d => v.2 j) he
    simp [direction] at h

/-- The exceptional set can be chosen before selecting the deleted axis. -/
theorem exists_slot_direction_supported (a : Fin (d + 1)) (hN : 0 < N)
    (hz : w.2 ∈ cube d) (hd : ∀ i : Fin N, DifferentiableAt ℝ (slotPath d i) w) :
    ∃ b : Fin N ⊕ Fin d, ∀ i : Fin N, ∀ j : Fin (d + 1), j ≠ a →
      fderiv ℝ (slotPath d i) w (direction b) j = 0 := by
  obtain ⟨b, hb⟩ := exists_slot_descent a hN hz
  refine ⟨b, fun i j hj => ?_⟩
  have h := hasFDerivAt_pi'.mp (hd i).hasFDerivAt j
  have he := Igusa.fderiv_eq_zero_of_eventually_const_left h.differentiableAt
    (direction b) (hb i j hj)
  rw [h.fderiv] at he
  exact he

theorem ae_slot_direction_supported (d : ℕ) (hN : 0 < N) :
    ∀ᵐ w ∂measure N d, ∀ a : Fin (d + 1), ∃ b : Fin N ⊕ Fin d,
      ∀ i : Fin N, ∀ j : Fin (d + 1), j ≠ a →
        fderiv ℝ (slotPath d i) w (direction b) j = 0 := by
  filter_upwards [ae_restrict_mem ((measurable_ordered N).prod (measurable_cube d)),
    ae_slotPath N d] with w hw hd
  exact fun a => exists_slot_direction_supported a hN hw.2 (fun i => (hd i).2.1)

end GlobalResolutions.Kernel
