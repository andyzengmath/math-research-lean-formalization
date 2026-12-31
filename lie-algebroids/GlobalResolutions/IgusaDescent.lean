module

public import GlobalResolutions.AssignedProduct
public import GlobalResolutions.IgusaHeightCases
public import GlobalResolutions.IgusaTime

@[expose] public section

/-!
# A common displacement for all evaluations of the path

After deletion of one output coordinate the joint evaluation is
constant on a short negative coordinate ray. The choice of ray is
made once for the whole word, before looking at any assignment.
-/

open Filter Topology

namespace GlobalResolutions.Kernel

open Igusa TimeShuffle

variable {N d : ℕ} {w : Times N × Times d}

theorem slotPath_add_height (w : Times N × Times d) (l : Fin d) (i : Fin N) (s : ℝ) :
    slotPath d i (w + s • direction (.inr l)) =
      theta (w.1 i, w.2 + s • Pi.single l 1) := by
  simp [slotPath, sampleTime, direction]

theorem slotPath_add_time (w : Times N × Times d) (i : Fin N) (s : ℝ) :
    slotPath d i (w + s • direction (.inl i)) = theta (w.1 i + s, w.2) := by
  simp [slotPath, sampleTime, direction]

theorem slotPath_add_time_of_ne (w : Times N × Times d) (i l : Fin N) (hi : i ≠ l) (s : ℝ) :
    slotPath d i (w + s • direction (.inl l)) = slotPath d i w := by
  simp [slotPath, sampleTime, direction, Pi.single_eq_of_ne hi]

/-- The times can be arbitrary real numbers. Ties and cube boundary points are allowed. -/
theorem exists_slot_descent (a : Fin (d + 1)) (hN : 0 < N) (hz : w.2 ∈ cube d) :
    ∃ b : Fin N ⊕ Fin d, ∀ i : Fin N, ∀ j : Fin (d + 1), j ≠ a →
      ∀ᶠ s : ℝ in 𝓝[<] 0, slotPath d i (w + s • direction b) j = slotPath d i w j := by
  cases a using Fin.cases with
  | zero =>
    cases d with
    | zero => exact ⟨.inl ⟨0, hN⟩, fun _ j hj => (hj (Fin.eq_zero j)).elim⟩
    | succ d =>
      refine ⟨.inr 0, fun i j hj => ?_⟩
      simp_rw [slotPath_add_height]
      exact theta_lower_first (w.1 i) w.2 j hj
  | succ k =>
    by_cases h : heights w.2 k.succ < heights w.2 k.castSucc
    · obtain ⟨l, hl⟩ := free_of_lt_predecessor hz h
      refine ⟨.inr l, fun i j hj => ?_⟩
      simp_rw [slotPath_add_height]
      exact theta_lower_deleted k l hl h.le (w.1 i) j hj
    by_cases ht : ∃ l : Fin N,
        max 0 (ramp (w.1 l) k.succ) < heights w.2 k.castSucc ∧
        heights w.2 k.castSucc ≤ max 0 (ramp (w.1 l) k.castSucc)
    · obtain ⟨l, hlo, hhi⟩ := ht
      refine ⟨.inl l, fun i j hj => ?_⟩
      by_cases hi : i = l
      · subst i
        simp_rw [slotPath_add_time]
        exact theta_lower_time hz hlo hhi j hj
      · exact Eventually.of_forall fun s => congrFun (slotPath_add_time_of_ne w i l hi s) j
    · refine ⟨.inr k, fun i j _ => ?_⟩
      simp_rw [slotPath_add_height]
      exact theta_lower_predecessor k (le_of_not_gt h) (fun he => ht ⟨i, he⟩) j

/-- Finiteness lets one take a single interval for every slot and surviving coordinate. -/
theorem exists_joint_descent (a : Fin (d + 1)) (hN : 0 < N) (hz : w.2 ∈ cube d) :
    ∃ b : Fin N ⊕ Fin d, ∀ᶠ s : ℝ in 𝓝[<] 0,
      ∀ i : Fin N, ∀ j : Fin (d + 1), j ≠ a →
        slotPath d i (w + s • direction b) j = slotPath d i w j := by
  obtain ⟨b, hb⟩ := exists_slot_descent a hN hz
  refine ⟨b, eventually_all.mpr fun i => eventually_all.mpr fun j => ?_⟩
  by_cases hj : j = a
  · exact Eventually.of_forall fun _ h => (h hj).elim
  · exact (hb i j hj).mono fun _ hs _ => hs

end GlobalResolutions.Kernel
