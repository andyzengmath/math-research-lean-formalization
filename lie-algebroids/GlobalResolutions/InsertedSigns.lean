module

public import GlobalResolutions.InsertedDegrees
public import GlobalResolutions.WordExponent

@[expose] public section

/-!
# The suspended matrix sign

Collecting all coefficients leaves the scalar word sign. The three
local identities convert the total-degree signs for differentiation,
ordered wedge and the graded cup into the scalar prefix signs.
-/

namespace GlobalResolutions.Kernel.Bar.Inserted

open FunctionWord TimeShuffle

private theorem head_exponent {n : ℕ} (q : Fin (n + 1) → ℕ) :
    Raw.wordExponent q = (q 0 : ℤ) + (n : ℤ) * ((q 0 : ℤ) - 1) +
      Raw.wordExponent (fun j : Fin n => q j.succ) := by
  have hp (i : Fin n) : Raw.suspendedPrefix q i.succ =
      (q 0 : ℤ) - 1 + Raw.suspendedPrefix (fun j : Fin n => q j.succ) i := by
    simp only [Raw.suspendedPrefix, ← Finset.filter_gt_eq_Iio, Finset.sum_filter,
      Fin.sum_univ_succ]
    simp
  have hz : Raw.suspendedPrefix q 0 = 0 := by
    simp [Raw.suspendedPrefix, ← Finset.filter_gt_eq_Iio]
  rw [Raw.wordExponent, Fin.sum_univ_succ, Fin.sum_univ_succ (Raw.suspendedPrefix q), hz]
  simp_rw [hp]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Raw.wordExponent]
  ring

private theorem cost_parity {N : ℕ} (m : Fin N → ℤ) (q : Fin N → ℕ) :
    ∃ k : ℤ, cost (List.ofFn fun i => (m i, q i)) =
      crossing (List.ofFn fun i => (m i, q i)) + Raw.wordExponent q + 2 * k := by
  induction N with
  | zero => exact ⟨0, by simp [cost, crossing, Raw.wordExponent]⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih (fun i => m i.succ) (fun i => q i.succ)
    refine ⟨k + (n : ℤ) * (m 0 - (q 0 : ℤ)), ?_⟩
    rw [List.ofFn_succ, cost, crossing, hk, head_exponent]
    simp only [excess, List.length_ofFn]
    ring

private theorem nz : (-1 : ℝ) ≠ 0 := neg_ne_zero.mpr one_ne_zero

private theorem same_sign {x y : ℤ} (k : ℤ) (h : x = y + 2 * k) :
    (-1 : ℝ) ^ x = (-1 : ℝ) ^ y := by
  rw [h, zpow_add₀ nz, (even_two_mul k).neg_one_zpow, mul_one]

private theorem neg_sign (x : ℤ) : -((-1 : ℝ) ^ x) = (-1 : ℝ) ^ (x - 1) := by
  rw [zpow_sub_one₀ nz, inv_neg, inv_one, mul_neg_one]

theorem cost_sign {N : ℕ} (m : Fin N → ℤ) (q : Fin N → ℕ) :
    (-1 : ℝ) ^ cost (List.ofFn fun i => (m i, q i)) =
      (-1 : ℝ) ^ crossing (List.ofFn fun i => (m i, q i)) *
        (-1 : ℝ) ^ Raw.wordExponent q := by
  obtain ⟨k, hk⟩ := cost_parity m q
  rw [← zpow_add₀ nz]
  exact same_sign k hk

theorem derivative_sign (l r : List (ℤ × ℕ)) (a : ℤ × ℕ) :
    (-1 : ℝ) ^ weight l * (-1 : ℝ) ^ crossing (l ++ (a.1 + 1, a.2 + 1) :: r) =
      (-1 : ℝ) ^ crossing (l ++ a :: r) * (-1 : ℝ) ^ excess l := by
  rw [← zpow_add₀ nz, ← zpow_add₀ nz]
  apply same_sign (weight l - excess l)
  simp [crossing_append, crossing, excess, ord]
  ring

theorem merger_sign (l r : List (ℤ × ℕ)) (a b : ℤ × ℕ) :
    -((-1 : ℝ) ^ (weight l + a.1)) *
        (-1 : ℝ) ^ crossing (l ++ (a.1 + b.1, a.2 + b.2) :: r) *
        (-1 : ℝ) ^ ((a.1 - (a.2 : ℤ)) * (b.2 : ℤ)) =
      (-1 : ℝ) ^ crossing (l ++ a :: b :: r) * (-1 : ℝ) ^ excess (l ++ [a]) := by
  rw [neg_sign, ← zpow_add₀ nz, ← zpow_add₀ nz, ← zpow_add₀ nz]
  apply same_sign (weight l - excess l + (a.1 - (a.2 : ℤ)))
  simp [crossing_append, crossing, excess, ord]
  ring

theorem cut_sign (l r : List (ℤ × ℕ)) (u v : ℕ)
    (hu : 1 + excess l = (u : ℤ)) (hv : 1 + excess r = (v : ℤ)) :
    -((-1 : ℝ) ^ ((1 + weight l) + (1 + weight l - (u : ℤ)) * (v : ℤ))) *
        (-1 : ℝ) ^ crossing l * (-1 : ℝ) ^ crossing r =
      (-1 : ℝ) ^ crossing (l ++ r) * (-1 : ℝ) ^ excess l := by
  rw [neg_sign, ← zpow_add₀ nz, ← zpow_add₀ nz, ← zpow_add₀ nz]
  apply same_sign (weight l - excess l)
  rw [← hu, ← hv, crossing_append]
  ring

end GlobalResolutions.Kernel.Bar.Inserted
