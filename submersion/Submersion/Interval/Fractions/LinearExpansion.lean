module

public import Submersion.Interval.Fractions.Outside

/-!
# Remainders at an exterior real center

Repeat division at the closest point of the interval. Each repetition
contributes one factor of the pole distance. A finite number suffices to
absorb the error into the quotient through any prescribed jet order.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local

variable {a z c B : ℝ} {m n : ℕ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {f : ℝ → V}

def partCost (m : ℕ) (B : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => B + 2^m * 1 * partCost m B n

theorem partCost_nonneg (m : ℕ) (p : 0 ≤ B) (n : ℕ) : 0 ≤ partCost m B n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [partCost]; positivity

theorem partial_line (ha : 0 < a) (h : Closest a z c) (b : Bound (window a) (m+n) f B) :
    ∃ (G R : ℝ → V) (u : V), Bound (window a) m G (partCost m B n) ∧
      Bound (window a) m R B ∧
      ∀ x ∈ window a, f x = (x-z) • G x + u + (z-c)^n • R x := by
  induction n generalizing f with
  | zero =>
    refine ⟨fun _ ↦ 0, f, 0, Bound.zero le_rfl, b, fun x _ ↦ ?_⟩
    simp
  | succ n ih =>
    have bd := divided_bound ha h.mem (n := m+n) b
    obtain ⟨G, R, u, bg, br, eq⟩ := ih bd
    have k : ‖z-c‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact h.gap
    refine ⟨fun t ↦ divided c f t + (z-c) • G t, R, f c + (z-c) • u,
      (bd.lower (by omega)).add ((constant_bound _ k).smul bg), br, ?_⟩
    intro t ht
    have e := identity ha h.mem b ht
    rw [eq t ht] at e
    dsimp only
    rw [eq t ht, ← sub_add_cancel (f t) (f c), e, pow_succ]
    module

def lineExpansionCost (m : ℕ) (B : ℝ) :=
  partCost m B (m+1) + 2^m * invLineCost m * (2^m * B)

theorem lineExpansionCost_nonneg (m : ℕ) (p : 0 ≤ B) : 0 ≤ lineExpansionCost m B := by
  have h := partCost_nonneg m p (m+1)
  have k := invLineCost_nonneg m
  unfold lineExpansionCost
  positivity

theorem line_expansion (ha : 0 < a) (h : Closest a z c) (out : z ∉ window a)
    (b : Bound (window a) (m+(m+1)) f B) :
    ∃ (G : ℝ → V) (u : V), Bound (window a) m G (lineExpansionCost m B) ∧
      ∀ x ∈ window a, f x = (x-z) • G x + u := by
  obtain ⟨G, R, u, bg, br, eq⟩ := partial_line (m := m) (n := m+1) ha h b
  have l : ‖(z-c)^(m+1)‖ ≤ |z-c|^(m+1) := by rw [norm_pow, Real.norm_eq_abs]
  have err := (constant_bound m l).smul br
  rw [mul_right_comm (2^m)] at err
  have small := absorb_line (h.positive out) h.gap h.lower err
  refine ⟨_, u, bg.add small, fun x hx ↦ ?_⟩
  have ne := abs_pos.mp ((h.positive out).trans_le (h.lower x hx))
  rw [eq x hx, smul_add, smul_inv_smul₀ ne, add_right_comm]

theorem small_line (ha : 0 < a) (h : Closest a z c)
    (b : Bound (window a) n f B) {u : V} (eq : ∀ x ∈ window a, (x-z) • f x = u) :
    ‖u‖ ≤ B * |z-c|^n := by
  induction n generalizing f u with
  | zero =>
    rw [← eq c h.mem, norm_smul, Real.norm_eq_abs, abs_sub_comm, pow_zero, mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.gap).trans (value b h.mem)
  | succ n ih =>
    have bd := divided_bound ha h.mem b
    have atc := eq c h.mem
    have shift (x) (hx : x ∈ window a) : (x-z) • divided c f x = -f c := by
      refine extend_eq (F := fun t ↦ (t-z) • divided c f t) (G := fun _ ↦ -f c)
        ha (finite_singleton c) ?_ hx
        ((continuousAt_id.sub continuousAt_const).smul (bd.smooth x hx).continuousAt)
        continuousAt_const
      intro t ht ne
      apply (smul_right_inj (sub_ne_zero.mpr (show t ≠ c from ne))).mp
      rw [smul_comm (t-c), ← identity ha h.mem b ht, smul_sub, eq t ht, ← atc]
      module
    have est := ih bd shift
    rw [norm_neg] at est
    rw [← atc, norm_smul, Real.norm_eq_abs, abs_sub_comm, pow_succ', mul_left_comm B]
    exact mul_le_mul_of_nonneg_left est (abs_nonneg _)

end Submersion.Interval.Fractions
