module

public import GlobalResolutions.IgusaHeight

@[expose] public section

/-!
# The two choices of a free height

For the first deletion the first free height is absent from every
surviving tail. At a later deletion, one can lower the deleted height
when its predecessor dominates it. In the opposite order, the
predecessor can be lowered unless a time crosses the intervening gap.
-/

open Filter Topology

namespace GlobalResolutions.Kernel.Igusa

variable {d : ℕ} {z : Times d} {t : ℝ}

/-- No surviving coordinate uses the first height. -/
theorem theta_lower_first (t : ℝ) (z : Times (d + 1)) (i : Fin (d + 2)) (hi : i ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[<] 0, theta (t, z + s • Pi.single 0 1) i = theta (t, z) i := by
  filter_upwards [self_mem_nhdsWithin] with s hs
  apply theta_lower_height t z 0 i (le_of_lt (show s < 0 from hs))
  exact fun h => (hi (le_antisymm h (Fin.zero_le _))).elim

/-- A strictly smaller successor height cannot be the terminal height. -/
theorem free_of_lt_predecessor (hz : z ∈ cube d) {k : Fin d}
    (hlt : heights z k.succ < heights z k.castSucc) :
    ∃ l : Fin d, l.castSucc = k.succ := by
  apply Fin.eq_castSucc_of_ne_last
  intro he
  rw [he, heights, Fin.snoc_last] at hlt
  exact hlt.not_ge (heights_bounds hz k.castSucc).2

theorem theta_lower_deleted (k l : Fin d) (hl : l.castSucc = k.succ)
    (hle : heights z k.succ ≤ heights z k.castSucc)
    (t : ℝ) (i : Fin (d + 1)) (hi : i ≠ k.succ) :
    ∀ᶠ s : ℝ in 𝓝[<] 0, theta (t, z + s • Pi.single l 1) i = theta (t, z) i := by
  filter_upwards [self_mem_nhdsWithin] with s hs
  apply theta_lower_height t z l i (le_of_lt (show s < 0 from hs))
  rw [hl]
  intro h
  refine ⟨k.castSucc, Fin.le_castSucc_iff.mpr (lt_of_le_of_ne h hi),
    (Fin.castSucc_lt_succ (i := k)).ne, min_le_min hle (max_le_max le_rfl ?_)⟩
  exact (le_add_of_nonneg_right zero_le_one).trans (ramp_gap Fin.castSucc_lt_succ t)

theorem theta_lower_predecessor (k : Fin d)
    (hle : heights z k.castSucc ≤ heights z k.succ)
    (ht : ¬ (max 0 (ramp t k.succ) < heights z k.castSucc ∧
      heights z k.castSucc ≤ max 0 (ramp t k.castSucc)))
    (i : Fin (d + 1)) :
    ∀ᶠ s : ℝ in 𝓝[<] 0, theta (t, z + s • Pi.single k 1) i = theta (t, z) i := by
  by_cases h : heights z k.castSucc ≤ max 0 (ramp t k.castSucc)
  · have hnext := le_of_not_gt (fun h' => ht ⟨h', h⟩)
    filter_upwards [self_mem_nhdsWithin] with s hs
    apply theta_lower_height t z k i (le_of_lt (show s < 0 from hs))
    intro hki
    refine ⟨k.succ, hki.trans Fin.castSucc_lt_succ.le, Fin.castSucc_lt_succ.ne',
      (min_le_left _ _).trans (le_min hle hnext)⟩
  · have hslack := lt_of_not_ge h
    have hsmall : ∀ᶠ s : ℝ in 𝓝 0, max 0 (ramp t k.castSucc) < heights z k.castSucc + s :=
      (show ContinuousAt (fun s : ℝ => heights z k.castSucc + s) 0 by fun_prop).eventually
        (eventually_gt_nhds (by simpa only [add_zero] using hslack))
    filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds] with s hs
    apply congrArg (fun y => tailMax y i)
    funext j
    by_cases hj : j = k.castSucc
    · subst j
      rw [coordinate_add_height, min_eq_right hs.le]
      exact (min_eq_right hslack.le).symm
    · exact coordinate_add_height_of_ne t z k s j hj

end GlobalResolutions.Kernel.Igusa
