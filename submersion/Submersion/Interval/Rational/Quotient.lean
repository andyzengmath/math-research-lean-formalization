module

public import Submersion.Interval.Rational.Expansion

/-!
# Two uniform estimates for products modulo the quadratic

An exact multiple with a controlled quotient gives a small evaluated
residue. Conversely a sufficiently small residue makes the full
quotient controlled even when the conjugate roots approach the line.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local.Rational

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {a z b A B K : ℝ} {m n p d : ℕ} {P Q : Mat d p} {u v : Fin p → V}
  {Z : ℝ → Mat d p} {Y : ℝ → Fin p → V}

theorem reciprocal_all (z : ℝ) (p : 0 < b) (le : b ≤ 1) (m : ℕ) :
    Bound (box (2*a)) m (reciprocal z b) (recipCost m / b^(m+2)) := by
  have c := recip_nonneg m
  refine ⟨fun _ _ ↦ (reciprocal_smooth z p).contDiffAt, by positivity, ?_⟩
  intro t _ j hj
  let d := max b ‖t-z‖
  have bd : b ≤ d := le_max_left _ _
  have pd := p.trans_le bd
  have lower : d^2 ≤ quad z b t := by
    unfold d quad
    rcases le_total b ‖t-z‖ with h | h
    · rw [max_eq_right h, Real.norm_eq_abs, sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_left (sq_nonneg _)
  rw [le_div_iff₀ (by positivity), pow_add, ← mul_assoc]
  have e := (le_div_iff₀ (pow_pos pd 2)).mp
    (reciprocal_bound p pd (le_max_right _ _) lower m j hj)
  have jle := (pow_le_pow_of_le_one p.le le hj).trans (pow_le_pow_left₀ p.le bd j)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left jle (norm_nonneg _))
    (pow_le_pow_left₀ p.le bd 2) (sq_nonneg _) (by positivity)).trans e

def smallCost (m : ℕ) (K : ℝ) := 2^m * recipCost m * Local.linearCost m K

theorem Small.quotient {c l : V} (s : Small b (m+3) K c l) (k : 0 ≤ K)
    (ha : a ∈ Ioo (0:ℝ) (1/4)) (hz : z ∈ box a) (hb : b ∈ Ioo (0:ℝ) a) :
    Bound (box (2*a)) m (fun t ↦ reciprocal z b t • (c + (t-z) • l)) (smallCost m K) := by
  have p := hb.1
  have le : b ≤ 1 := by linarith [hb.2, ha.2]
  obtain ⟨hc, hl⟩ := s.both p le k
  apply ((reciprocal_all z p le m).smul (affine_bound ha hz m hc hl)).weaken
  apply le_of_eq
  unfold smallCost Local.linearCost
  field_simp

theorem small_product [CompleteSpace V] (ha : a ∈ Ioo (0:ℝ) (1/4))
    (hz : z ∈ box a) (hb : b ∈ Ioo (0:ℝ) a)
    (e : Expansion a z b (n+1) A Z P Q) (f : Expansion a z b (n+1) B Y u v)
    {T : ℝ → Fin d → V} (bt : Bound (box (2*a)) (n+1) T K)
    (eq : ∀ t ∈ box (2*a), mix (Z t) (Y t) = quad z b t • T t) :
    Small b n (K + expense (n+1) p A B) (realPart b P Q u v) (imagPart P Q u v) := by
  obtain ⟨g, bg, eg⟩ := e.product ha hz f
  apply small_of_divisible ha hz hb (bt.sub bg)
  intro t ht
  rw [smul_sub, ← eq t ht, eg t ht, add_sub_cancel_left]

theorem divide_product (ha : a ∈ Ioo (0:ℝ) (1/4)) (hz : z ∈ box a) (hb : b ∈ Ioo (0:ℝ) a)
    (e : Expansion a z b m A Z P Q) (f : Expansion a z b m B Y u v)
    (k : 0 ≤ K) (s : Small b (m+3) K (realPart b P Q u v) (imagPart P Q u v)) :
    ∃ g, Bound (box (2*a)) m g (expense m p A B + smallCost m K) ∧
      ∀ t ∈ box (2*a), mix (Z t) (Y t) = quad z b t • g t := by
  obtain ⟨g, bg, eg⟩ := e.product ha hz f
  refine ⟨_, bg.add (s.quotient k ha hz hb), ?_⟩
  intro t ht
  rw [smul_add, reciprocal, smul_inv_smul₀ (quad_pos z hb.1 t).ne']
  exact eg t ht

end Submersion.Interval.Local.Rational
