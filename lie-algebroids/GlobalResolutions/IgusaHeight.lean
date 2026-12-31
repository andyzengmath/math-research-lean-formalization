module

public import GlobalResolutions.IgusaPath

@[expose] public section

/-!
# Changing one height in the clipped path

A tail maximum ignores a changed coordinate if the tail contains
another entry dominating it before and after the change. This applies
also at equal heights and on the boundary of the cube.
-/

open Set

namespace GlobalResolutions.Kernel.Igusa

variable {d : ℕ} {z : Times d} {t s : ℝ}

theorem heights_bounds (hz : z ∈ cube d) (j : Fin (d + 1)) :
    heights z j ∈ Icc (0 : ℝ) 1 := by
  cases j using Fin.lastCases with
  | last => simp [heights]
  | cast i => simpa only [heights, Fin.snoc_castSucc] using hz i (mem_univ _)

/-- Increasing the index by at least one lowers the ramp by at least one. -/
theorem ramp_gap {i j : Fin (d + 1)} (h : i < j) (t : ℝ) :
    ramp t j + 1 ≤ ramp t i := by
  have hij : (i.val : ℝ) + 1 ≤ j.val := by
    exact_mod_cast (show i.val + 1 ≤ j.val from h)
  unfold ramp
  linarith

theorem tailMax_eq_of_dominated {u v : Times (d + 1)} (a i : Fin (d + 1))
    (off : ∀ j, j ≠ a → u j = v j)
    (hide : i ≤ a → ∃ b, i ≤ b ∧ u a ≤ v b ∧ v a ≤ u b) :
    tailMax u i = tailMax v i := by
  apply le_antisymm
  · refine Finset.sup'_le Finset.nonempty_Ici _ fun j hj => ?_
    by_cases h : j = a
    · subst j
      obtain ⟨b, hb, hu, _⟩ := hide (Finset.mem_Ici.mp hj)
      exact Finset.le_sup'_of_le _ (Finset.mem_Ici.mpr hb) hu
    · exact Finset.le_sup'_of_le _ hj (off j h).le
  · refine Finset.sup'_le Finset.nonempty_Ici _ fun j hj => ?_
    by_cases h : j = a
    · subst j
      obtain ⟨b, hb, _, hv⟩ := hide (Finset.mem_Ici.mp hj)
      exact Finset.le_sup'_of_le _ (Finset.mem_Ici.mpr hb) hv
    · exact Finset.le_sup'_of_le _ hj (off j h).ge

theorem coordinate_add_height (t : ℝ) (z : Times d) (k : Fin d) (s : ℝ) :
    coordinate (t, z + s • Pi.single k 1) k.castSucc =
      min (heights z k.castSucc + s) (max 0 (ramp t k.castSucc)) := by
  simp [coordinate, heights]

theorem coordinate_add_height_of_ne (t : ℝ) (z : Times d) (k : Fin d) (s : ℝ)
    (j : Fin (d + 1)) (hj : j ≠ k.castSucc) :
    coordinate (t, z + s • Pi.single k 1) j = coordinate (t, z) j := by
  cases j using Fin.lastCases with
  | last => simp [coordinate, heights]
  | cast i =>
    have hi : i ≠ k := fun h => hj (congrArg Fin.castSucc h)
    simp [coordinate, heights, Pi.single_eq_of_ne hi]

theorem coordinate_lower_height (t : ℝ) (z : Times d) (k : Fin d) (hs : s ≤ 0) :
    coordinate (t, z + s • Pi.single k 1) k.castSucc ≤ coordinate (t, z) k.castSucc := by
  rw [coordinate_add_height]
  exact min_le_min (add_le_of_nonpos_right hs) le_rfl

/-- Lower a single free height whose entry is hidden in this tail. -/
theorem theta_lower_height (t : ℝ) (z : Times d) (k : Fin d) (i : Fin (d + 1))
    (hs : s ≤ 0)
    (hide : i ≤ k.castSucc → ∃ b, i ≤ b ∧ b ≠ k.castSucc ∧
      coordinate (t, z) k.castSucc ≤ coordinate (t, z) b) :
    theta (t, z + s • Pi.single k 1) i = theta (t, z) i := by
  refine tailMax_eq_of_dominated k.castSucc i (coordinate_add_height_of_ne t z k s) ?_
  intro h
  obtain ⟨b, hb, hne, hle⟩ := hide h
  refine ⟨b, hb, (coordinate_lower_height t z k hs).trans hle, ?_⟩
  rw [coordinate_add_height_of_ne t z k s b hne]
  exact hle

end GlobalResolutions.Kernel.Igusa
