module

public import GlobalResolutions.HeightStationary
public import GlobalResolutions.PausePath
public import GlobalResolutions.PauseNull

@[expose] public section

/-!
# The trace on the deleted interval

At any height tuple in the cube the substituted path is stationary
in the open interval. The two knots have measure zero.
-/

open Set Filter MeasureTheory GlobalResolutions.Kernel.Pause
open scoped Topology

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {m n : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ} (f : ∀ k, Coefficient E A (m + 1) (q k))
    (r : ℕ) (x : E) (j : Fin (m + 1))

/-- A sample on the open pause makes its time direction invisible to every slot. -/
theorem heightTop_on_pause {w : Times (n + 1) × Times m} (hz : w.2 ∈ cube m)
    (i : Fin (n + 1)) (hi : w.1 i ∈ Ioo (start j) (stop j)) :
    heightTop theta f r x j 0 w = 0 := by
  apply heightTop_zero_of_stationary theta f r x j 0 w i
  filter_upwards [isOpen_Ioo.mem_nhds hi] with t ht
  rw [theta_zero_height j t hz, theta_zero_height j _ hz,
    erase_pause (Ioo_subset_Icc_self ht), erase_pause (Ioo_subset_Icc_self hi)]

/-- Only knots need to be excluded to remove the entire complement of the moving set. -/
theorem heightTop_inactive :
    ∀ᵐ w ∂measure (n + 1) m, w ∉ active (n + 1) j → heightTop theta f r x j 0 w = 0 := by
  filter_upwards [ae_off_seams (n + 1) j,
    ae_restrict_mem ((measurable_ordered (n + 1)).prod (measurable_cube m))] with w ht hw
  intro hn
  obtain ⟨i, hi⟩ := not_forall.mp (show ¬∀ i, w.1 i ∈ moving j from fun h => hn ⟨hw, h⟩)
  exact heightTop_on_pause f r x j hw.2 i
    ⟨(lt_or_gt_of_ne (ht i).1).resolve_left (fun h => hi (Or.inl h)),
      (lt_or_gt_of_ne (ht i).2).resolve_right (fun h => hi (Or.inr h))⟩

end GlobalResolutions.Kernel.TimeShuffle.Raw
