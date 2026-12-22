module

public import Submersion.Factorization.Positive.Phase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.LinearCombination

/-!
# Acceleration of the rotating Gram columns

One calculation applies to (cos, −sin) and (sin, cos) by interchanging
the scalar factors and their angular derivatives.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Positive

open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {I U : Set ℝ} {G : ℝ → H →L[ℝ] H} {w : ℝ → H} {v φ c d : ℝ → ℝ}
  {x l θ : ℝ}

theorem Root.rotated (a : Root U G w) (hx : x ∈ U)
    (dc : ∀ t ∈ U, HasDerivAt c (d t * v t) t)
    (dd : HasDerivAt d (-c x * v x) x) (val : v x = (jet w x).omega l)
    (dv : HasDerivAt v ((jet w x).omegaRate l θ) x) :
    deriv (deriv (fun t ↦ c t • w t)) x =
      c x • (jet w x).direct l + d x • (jet w x).mixed l θ := by
  have e : deriv (fun t ↦ c t • w t) =ᶠ[𝓝 x] fun t ↦
      c t • deriv w t + (d t * v t) • w t := by
    filter_upwards [a.op.eventually_mem hx] with t ht
    exact ((dc t ht).fun_smul (a.derivatives ht).1).deriv
  obtain ⟨dw, dw', _⟩ := a.derivatives hx
  rw [e.deriv_eq, (((dc x hx).fun_smul dw').fun_add
    ((dd.fun_mul dv).fun_smul dw)).deriv, val, Jet.direct, Jet.mixed]
  simp only [jet]
  module

theorem Root.rotation_bound (a : Root U G w) (hx : x ∈ U)
    (dc : ∀ t ∈ U, HasDerivAt c (d t * v t) t)
    (dd : HasDerivAt d (-c x * v x) x) (hc : |c x| ≤ 1) (hd : |d x| ≤ 1)
    (b : (jet w x).Budget l θ) (val : v x = (jet w x).omega l)
    (dv : HasDerivAt v ((jet w x).omegaRate l θ) x) :
    ‖deriv (deriv (fun t ↦ c t • w t)) x‖ ≤ 5606*l := by
  rw [a.rotated hx dc dd val dv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have le := add_le_add (mul_le_of_le_one_left
    (norm_nonneg ((jet w x).direct l)) hc)
    (mul_le_of_le_one_left (norm_nonneg ((jet w x).mixed l θ)) hd)
  exact le.trans (by linarith only [b.toBounds.direct_le, b.mixed_le])

theorem Phase.bound (h : Phase I v φ) (a : Root (I \ {0}) G w) (hx : x ∈ I \ {0})
    (b : (jet w x).Budget l θ) (val : v x = (jet w x).omega l)
    (dv : HasDerivAt v ((jet w x).omegaRate l θ) x) :
    ‖deriv (deriv (fun t ↦ Real.cos (φ t) • w t)) x‖ ≤ 5606*l ∧
    ‖deriv (deriv (fun t ↦ Real.sin (φ t) • w t)) x‖ ≤ 5606*l := by
  constructor
  · apply a.rotation_bound (d := fun t ↦ -Real.sin (φ t)) hx
      (fun t ht ↦ (h.rate t ht).cos) _ (Real.abs_cos_le_one _) _ b val dv
    · exact (h.rate x hx).sin.fun_neg.congr_deriv (neg_mul _ _).symm
    · rw [abs_neg]
      exact Real.abs_sin_le_one _
  · exact a.rotation_bound (d := fun t ↦ Real.cos (φ t)) hx
      (fun t ht ↦ (h.rate t ht).sin) (h.rate x hx).cos
      (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) b val dv

theorem Root.gram (a : Root (I \ {0}) G w) (g : PositiveCurve I G)
    (z : w 0 = 0) (φ : ℝ → ℝ) :
    Gram I G (fun t ↦ Real.cos (φ t) • w t) (fun t ↦ Real.sin (φ t) • w t) := by
  intro x hx y
  by_cases hz : x = 0
  · subst x
    simp [z, g.rapid.zero]
  have e := a.eq x ⟨hx, hz⟩ y
  rw [e, real_inner_smul_left, real_inner_smul_left, smul_smul, smul_smul, ← add_smul]
  congr 1
  linear_combination -⟪w x, y⟫_ℝ * Real.cos_sq_add_sin_sq (φ x)

end Submersion.Factorization.Positive
