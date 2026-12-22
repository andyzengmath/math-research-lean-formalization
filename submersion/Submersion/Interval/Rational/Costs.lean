module

public import Submersion.Interval.Rational.Coefficients

/-!
# The three operator coefficients stay bounded as b tends to zero

The diagonal eigenvalues near zero are paired with those near one.
The reciprocal of b occurs only on the component whose norm already
contains a compensating small factor.
-/

@[expose] public section

noncomputable section

namespace Submersion.Interval.Local.Rational

open Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P : Twin E →ₗ[ℝ] Twin E} {v : E} {b r : ℝ}

namespace Coeff

def AtMostOne (T : Coeff E) (x : E) :=
  ‖T.base x‖ ≤ 1 ∧ ‖T.slope x‖ ≤ 1 ∧ ‖T.rest x‖ ≤ 1

theorem Acts.le {T : Coeff E} {c l k : E} (e : T.Acts v c l k)
    (hc : ‖c‖ ≤ 1) (hl : ‖l‖ ≤ 1) (hk : ‖k‖ ≤ 1) : T.AtMostOne v := by
  simpa only [AtMostOne, e.base, e.slope, e.rest] using And.intro hc (And.intro hl hk)

structure Controlled (T : Coeff E) (K : ℝ) : Prop where
  base : ∀ x, ‖T.base x‖ ≤ K*‖x‖
  slope : ∀ x, ‖T.slope x‖ ≤ K*‖x‖
  rest : ∀ x, ‖T.rest x‖ ≤ K*‖x‖

theorem controlled_of_eigen [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] E} (h : A.IsSymmetric)
    (T : Coeff E) (e : ∀ (r : ℝ) (x : E), ‖x‖ = 1 → A x = r • x → T.AtMostOne x) :
    T.Controlled (finrank ℝ E) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mul_one] using Modes.norm_on h T.base (fun r x u hx ↦ (e r x u hx).1)
  · simpa only [mul_one] using Modes.norm_on h T.slope (fun r x u hx ↦ (e r x u hx).2.1)
  · simpa only [mul_one] using Modes.norm_on h T.rest (fun r x u hx ↦ (e r x u hx).2.2)

end Coeff

namespace Factors

variable (h : Invariant P)
include h

theorem high_norm (p : 0 < b) (e : diagonal P v = r • v) (u : ‖v‖ = 1)
    (hr : High b r) (pr : 0 < r) : ‖(b*r)⁻¹ • cross P v‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [h.norm_sq e u]
  unfold High at hr
  exact (mul_le_mul_of_nonneg_left hr.le pr.le).trans_eq (by ring)

theorem middle_norm (p : 0 < b) (e : diagonal P v = r • v) (u : ‖v‖ = 1)
    (hs : ¬High b (1-r)) (pr : 0 < r) : ‖(b/r) • cross P v‖ ≤ 1 := by
  have t : b^2*(1-r) ≤ r := by unfold High at hs; linarith
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_one pr]
  apply (sq_le_sq₀ (by positivity) pr.le).mp
  rw [mul_pow, h.norm_sq e u]
  linarith only [mul_le_mul_of_nonneg_left t pr.le]

variable [FiniteDimensional ℝ E]

theorem unit_bounds (p : 0 < b) (le : b ≤ 1) (u : ‖v‖ = 1) (e : diagonal P v = r • v) :
    (left h b).AtMostOne v ∧ (right h b).AtMostOne v := by
  obtain ⟨l, g⟩ := h.range e u
  have z : ‖(0 : E)‖ ≤ 1 := by simp
  rcases bands p le l g with ⟨hr, _, pr⟩ | ⟨hr, hs, _⟩ | ⟨hr, hs, pr, _⟩
  · obtain ⟨d, f⟩ := high h e hr
    have c := high_norm h p e u hr pr
    exact ⟨d.le u.le c z, f.le z (by rw [neg_smul, norm_neg]; exact c) u.le⟩
  · obtain ⟨d, f⟩ := low h e hr hs
    exact ⟨d.le z z u.le, f.le u.le z z⟩
  · obtain ⟨d, f⟩ := middle h e hr hs
    have c := middle_norm h p e u hs pr
    exact ⟨d.le (by rw [neg_smul, norm_neg]; exact c) u.le z, f.le c u.le z⟩

theorem bounds (p : 0 < b) (le : b ≤ 1) :
    (left h b).Controlled (finrank ℝ E) ∧ (right h b).Controlled (finrank ℝ E) :=
  ⟨Coeff.controlled_of_eigen h.symmetric _ (fun _ _ u e ↦ (unit_bounds h p le u e).1),
    Coeff.controlled_of_eigen h.symmetric _ (fun _ _ u e ↦ (unit_bounds h p le u e).2)⟩

end Factors

end Submersion.Interval.Local.Rational
