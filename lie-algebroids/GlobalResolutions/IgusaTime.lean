module

public import GlobalResolutions.IgusaHeight

@[expose] public section

/-!
# Decreasing one time in the clipped path

If the ramp at k has reached its height while the next ramp is
strictly below that height, only entry k + 1 can vary for small
negative time increments. The preceding entry hides it from every
earlier tail.
-/

open Filter Set Topology

namespace GlobalResolutions.Kernel.Igusa

variable {d : ℕ} {z : Times d} {k : Fin d} {t u : ℝ}

theorem coordinate_saturated (hz : z ∈ cube d)
    (h : heights z k.castSucc ≤ ramp t k.castSucc)
    (j : Fin (d + 1)) (hj : j ≤ k.castSucc) :
    coordinate (t, z) j = heights z j := by
  apply min_eq_left
  refine le_trans ?_ (le_max_right _ _)
  rcases hj.eq_or_lt with hje | hjl
  · exact hje.symm ▸ h
  · have gap := ramp_gap hjl t
    have hlo := (heights_bounds hz k.castSucc).1
    have hhi := (heights_bounds hz j).2
    dsimp
    linarith

theorem coordinate_exhausted (hz : z ∈ cube d)
    (h : ramp t k.succ < heights z k.castSucc)
    (j : Fin (d + 1)) (hj : k.succ < j) :
    coordinate (t, z) j = 0 := by
  have hjt : ramp t j ≤ 0 := by
    have gap := ramp_gap hj t
    have hhi := (heights_bounds hz k.castSucc).2
    linarith
  exact (min_eq_right ((max_eq_left hjt).le.trans (heights_bounds hz j).1)).trans
    (max_eq_left hjt)

theorem theta_time_eq_of_hidden (hz : z ∈ cube d)
    (ht : heights z k.castSucc ≤ ramp t k.castSucc)
    (ht' : ramp t k.succ < heights z k.castSucc)
    (hu : heights z k.castSucc ≤ ramp u k.castSucc)
    (hu' : ramp u k.succ < heights z k.castSucc)
    (i : Fin (d + 1)) (hi : i ≠ k.succ) :
    theta (u, z) i = theta (t, z) i := by
  refine tailMax_eq_of_dominated k.succ i ?_ ?_
  · intro j hj
    rcases lt_or_gt_of_ne hj with h | h
    · have hjk := Fin.le_castSucc_iff.mpr h
      rw [coordinate_saturated hz hu j hjk, coordinate_saturated hz ht j hjk]
    · rw [coordinate_exhausted hz hu' j h, coordinate_exhausted hz ht' j h]
  · intro h
    refine ⟨k.castSucc, Fin.le_castSucc_iff.mpr (lt_of_le_of_ne h hi), ?_, ?_⟩
    · rw [coordinate_saturated hz ht _ le_rfl]
      exact (min_le_right _ _).trans (max_le (heights_bounds hz _).1 hu'.le)
    · rw [coordinate_saturated hz hu _ le_rfl]
      exact (min_le_right _ _).trans (max_le (heights_bounds hz _).1 ht'.le)

theorem theta_lower_time (hz : z ∈ cube d)
    (hlo : max 0 (ramp t k.succ) < heights z k.castSucc)
    (hhi : heights z k.castSucc ≤ max 0 (ramp t k.castSucc))
    (i : Fin (d + 1)) (hi : i ≠ k.succ) :
    ∀ᶠ s : ℝ in 𝓝[<] 0, theta (t + s, z) i = theta (t, z) i := by
  have hpos := (le_max_left _ _).trans_lt hlo
  have ht := (le_max_iff.mp hhi).resolve_left hpos.not_ge
  have ht' := (le_max_right _ _).trans_lt hlo
  have hr : Continuous (fun s : ℝ => ramp (t + s) k.succ) := by unfold ramp; fun_prop
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, ramp (t + s) k.succ < heights z k.castSucc :=
    hr.continuousAt.eventually (eventually_lt_nhds (by simpa using ht'))
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hneg
  apply theta_time_eq_of_hidden hz ht ht' _ hs i hi
  exact ht.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (add_le_of_nonpos_right (le_of_lt (show s < 0 from hneg))) (by positivity)) _)

end GlobalResolutions.Kernel.Igusa
