module

public import Submersion.Interval.Fractions.Lines
public import Submersion.Interval.Monic.Reciprocal

/-!
# The scale of a conjugate pair at its closest real point

The maximum of the horizontal gap and the imaginary part gives a lower
bound for the local reciprocal scale everywhere on the interval.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local

variable {a z c β ρ σ : ℝ}

structure Radius (a z c β ρ : ℝ) : Prop where
  center : Closest a z c
  pos : 0 < β
  imag : β ≤ ρ
  real : |z-c| ≤ ρ
  high : ρ ≤ 1
  low : ∀ t ∈ window a, ρ ≤ max β ‖t-z‖

theorem radius (ha : 0 < a) (hz : |z| ≤ a+1) (p : 0 < β) (le : β ≤ 1) :
    ∃ c ρ, Radius a z c β ρ := by
  obtain ⟨c, h⟩ := closest ha hz
  refine ⟨c, max β |z-c|, h, p, le_max_left _ _, le_max_right _ _,
    max_le le h.gap, fun t ht ↦ ?_⟩
  rw [Real.norm_eq_abs]
  exact max_le_max le_rfl (h.lower t ht)

theorem Radius.positive (h : Radius a z c β ρ) : 0 < ρ := h.pos.trans_le h.imag

theorem Radius.factor (h : Radius a z c β ρ) : Near a (quad z β) :=
  .quadratic z β h.center.center h.pos (h.imag.trans h.high)

theorem reciprocal_estimate (p : 0 < β) (s : 0 < σ) (le : σ ≤ 1)
    (floor : ∀ t ∈ window a, σ ≤ max β ‖t-z‖) (m : ℕ) :
    Bound (window a) m (reciprocal z β) (recipCost m / σ^(m+2)) := by
  have k := recip_nonneg m
  refine ⟨fun _ _ ↦ (reciprocal_smooth z p).contDiffAt, by positivity, ?_⟩
  intro x hx j hj
  let d := max β ‖x-z‖
  have bd : σ ≤ d := floor x hx
  have pd := s.trans_le bd
  have lower : d^2 ≤ quad z β x := by
    unfold d quad
    rcases le_total β ‖x-z‖ with h | h
    · rw [max_eq_right h, Real.norm_eq_abs, sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_left (sq_nonneg _)
  rw [le_div_iff₀ (by positivity), pow_add, ← mul_assoc]
  have bound := (le_div_iff₀ (pow_pos pd 2)).mp
    (reciprocal_bound p pd (le_max_right _ _) lower m j hj)
  have jl := (pow_le_pow_of_le_one s.le le hj).trans (pow_le_pow_left₀ s.le bd j)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left jl (norm_nonneg _))
    (pow_le_pow_left₀ s.le bd 2) (sq_nonneg _) (by positivity)).trans bound

theorem absorb_pair {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {m : ℕ} {K : ℝ} (p : 0 < β) (s : 0 < σ) (le : σ ≤ 1)
    (floor : ∀ t ∈ window a, σ ≤ max β ‖t-z‖)
    (b : Bound (window a) m f (K * σ^(m+2))) :
    Bound (window a) m (fun t ↦ reciprocal z β t • f t) (2^m * recipCost m * K) := by
  have h := (reciprocal_estimate p s le floor m).smul b
  rwa [show (2:ℝ)^m * (recipCost m / σ^(m+2)) * (K * σ^(m+2)) =
    2^m * recipCost m * K by field_simp] at h

end Submersion.Interval.Fractions
