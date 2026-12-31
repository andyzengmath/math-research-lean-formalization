module

public import GlobalResolutions.IgusaJointDerivative
public import GlobalResolutions.BarSimplexKernel

@[expose] public section

/-!
# The joint kernel after a simplex degeneracy

A repeated pair of vertices selects a coordinate of the path to ignore.
At every sample the postcomposed evaluations are constant along one
short ray. Almost everywhere this gives a common zero column of the
derivatives of all the postcomposed paths.
-/

open Filter MeasureTheory Topology

namespace GlobalResolutions.Kernel.Bar.SimplexMap

open TimeShuffle

variable {p d N : ℕ} (σ : SimplexMap p (d + 1))

theorem exists_slot_descent_map (hσ : ¬ StrictMono σ) (hN : 0 < N)
    {w : Times N × Times d} (hz : w.2 ∈ cube d) :
    ∃ b : Fin N ⊕ Fin d, ∀ᶠ s : ℝ in 𝓝[<] 0, ∀ i : Fin N,
      σ.map (slotPath d i (w + s • direction b)) = σ.map (slotPath d i w) := by
  obtain ⟨a, ha, _⟩ := σ.exists_collapsed hσ
  obtain ⟨b, hb⟩ := exists_joint_descent a hN hz
  refine ⟨b, hb.mono fun s hs i => (σ.map_eq_iff _ _).mpr fun j hj => ?_⟩
  exact hs i j (by rintro rfl; exact hj.ne ha)

/-- The exceptional set depends only on the number of slots and the cube dimension. -/
theorem ae_all_slot_kernel (d : ℕ) (hN : 0 < N) :
    ∀ᵐ w ∂measure N d, ∀ (p : ℕ) (τ : SimplexMap p (d + 1)), ¬ StrictMono τ →
      ∃ b : Fin N ⊕ Fin d, ∀ i : Fin N,
        τ.linear (fderiv ℝ (slotPath d i) w (direction b)) = 0 := by
  filter_upwards [ae_slot_direction_supported d hN] with w hw
  intro p τ hτ
  obtain ⟨a, ha, _⟩ := τ.exists_collapsed hτ
  obtain ⟨b, hb⟩ := hw a
  refine ⟨b, fun i => (τ.linear_eq_zero_iff _).mpr fun j hj => ?_⟩
  exact hb i j (by rintro rfl; exact hj.ne ha)

theorem ae_slot_kernel (hσ : ¬ StrictMono σ) (hN : 0 < N) :
    ∀ᵐ w ∂measure N d, ∃ b : Fin N ⊕ Fin d, ∀ i : Fin N,
      σ.linear (fderiv ℝ (slotPath d i) w (direction b)) = 0 :=
  (ae_all_slot_kernel d hN).mono fun _ hw => hw p σ hσ

theorem ae_slot_composite_kernel (hσ : ¬ StrictMono σ) (hN : 0 < N) :
    ∀ᵐ w ∂measure N d, ∃ b : Fin N ⊕ Fin d, direction b ≠ 0 ∧
      ∀ i : Fin N, DifferentiableAt ℝ (σ.map ∘ slotPath d i) w ∧
        fderiv ℝ (σ.map ∘ slotPath d i) w (direction b) = 0 := by
  filter_upwards [σ.ae_slot_kernel hσ hN, ae_slotPath N d] with w hw hd
  obtain ⟨b, hb⟩ := hw
  refine ⟨b, direction_ne_zero b, fun i => ?_⟩
  have h := (σ.hasFDerivAt _).comp w (hd i).2.1.hasFDerivAt
  exact ⟨h.differentiableAt, by rw [h.fderiv, ContinuousLinearMap.comp_apply, hb]⟩

end GlobalResolutions.Kernel.Bar.SimplexMap
