module

public import Submersion.Interval.Compact
public import Submersion.Euclidean

/-!
# Disjoint open intervals with a smooth copy of the entire line

The same shrinking interval is used in each coordinate. The
chosen maps have smooth left inverses throughout their intervals.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Compression

open Submersion.Interval

def radius (n : ℕ) := (1/4 : ℝ)^n
def window (n : ℕ) := Ioo (radius n) (3 * radius n)
def embed (n : ℕ) (x : ℝ) := radius n * (2 + intoBox x)
def recover (n : ℕ) (t : ℝ) := fromBox (t / radius n - 2)

variable {m n : ℕ}

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem radius_le (n : ℕ) : radius n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem narrow (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, 3 * radius n < ε := by
  have h : Tendsto radius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact (show Tendsto (fun n ↦ 3 * radius n) atTop (𝓝 0) by
    simpa using h.const_mul 3).eventually (gt_mem_nhds hε)

theorem separated (p : n < m) : 3 * radius m < radius n := by
  have le : radius m ≤ radius (n+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) p
  rw [show radius (n+1) = radius n * (1/4) from pow_succ _ _] at le
  linarith [radius_pos n]

theorem unique {t : ℝ} (h : t ∈ window n) (k : t ∈ window m) : n = m := by
  rcases lt_trichotomy n m with p | p | p
  · exact False.elim (not_lt_of_ge (separated p).le (h.1.trans k.2))
  · exact p
  exact False.elim (not_lt_of_ge (separated p).le (k.1.trans h.2))

theorem window_bound {t : ℝ} (h : t ∈ window n) : ‖t‖ < 3 * radius n := by
  rw [Real.norm_of_nonneg ((radius_pos n).trans h.1).le]
  exact h.2

theorem embed_mem (n : ℕ) (x : ℝ) : embed n x ∈ window n := by
  have k := (box_properties x).1
  have a : 1 < 2 + intoBox x := by nlinarith [sq_nonneg (intoBox x + 1)]
  have b : 2 + intoBox x < 3 := by nlinarith [sq_nonneg (intoBox x - 1)]
  unfold embed
  exact ⟨by simpa only [mul_one] using mul_lt_mul_of_pos_left a (radius_pos n),
    by simpa only [mul_comm (radius n) 3] using mul_lt_mul_of_pos_left b (radius_pos n)⟩

theorem recover_embed (n : ℕ) (x : ℝ) : recover n (embed n x) = x := by
  rw [recover, embed, mul_div_cancel_left₀ _ (radius_pos n).ne', add_sub_cancel_left]
  exact (box_properties x).2

theorem embed_smooth (n : ℕ) : ContDiff ℝ ∞ (embed n) :=
  contDiff_const.mul (contDiff_const.add box_smooth)

theorem recover_smooth (n : ℕ) : ContDiffOn ℝ ∞ (recover n) (window n) := by
  have a : ContDiff ℝ ∞ (fun x : ℝ ↦ x / radius n - 2) := by fun_prop
  refine (contDiffOn_const.mul a.contDiffOn).div
    (contDiffOn_const.sub (a.contDiffOn.pow 2)) ?_
  intro x hx
  have l : 1 < x / radius n := (one_lt_div (radius_pos n)).mpr hx.1
  have r : x / radius n < 3 := (div_lt_iff₀ (radius_pos n)).mpr hx.2
  exact (show 0 < 1 - (x / radius n - 2)^2 by nlinarith).ne'

end Submersion.Compression
