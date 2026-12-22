module

public import Submersion.Interval.Fractions.Radius
public import Submersion.Interval.Rational.Small

/-!
# Reduction of an affine remainder by a centered linear factor

Write X = t-z and d = z-c. Modulo X²+β², multiplication by X+d maps
(u,v) to (du-β²v,u+dv). In the weighted norm each step costs at most
twice the radius. The inverse relation comes from a divided difference.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local

variable {a z c β ρ B : ℝ} {m n : ℕ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u v : V}

theorem Radius.contract (h : Radius a z c β ρ) (s : Rational.Small ρ n B u v) :
    Rational.Small ρ (n+1) (2*B) ((z-c) • u - β^2 • v) (u + (z-c) • v) := by
  have p := h.positive.le
  have a : ‖(z-c) • v‖ ≤ ρ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h.real (norm_nonneg _)
  have b : ‖β^2 • v‖ ≤ ρ * (ρ * ‖v‖) := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), ← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.pos.le h.imag 2) (norm_nonneg _)
  constructor
  · refine (norm_sub_le _ _).trans ?_
    have l : ‖(z-c) • u‖ ≤ ρ * (B*ρ^n) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul h.real s.re (norm_nonneg _) p
    exact (add_le_add l (b.trans (mul_le_mul_of_nonneg_left s.im p))).trans_eq
      (by rw [pow_succ]; ring)
  exact (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add s.re (a.trans s.im))) p).trans_eq
      (by rw [pow_succ]; ring)

omit [NormedSpace ℝ V] in
theorem Radius.unweighted (h : Radius a z c β ρ) (k : 0 ≤ B)
    (s : Rational.Small ρ (n+1) B u v) : ‖u‖ ≤ B ∧ ‖v‖ ≤ B := by
  have t := s.both h.positive h.high k
  have le := mul_le_of_le_one_right k (pow_le_one₀ h.positive.le h.high (n := n))
  exact ⟨t.1.trans le, t.2.trans le⟩

omit [NormedSpace ℝ V] in
theorem Radius.change (h : Radius a z c β ρ) (k : 0 ≤ B) {L : ℕ}
    (w : ρ^L ≤ β) (s : Rational.Small ρ n B u v) (le : L*m ≤ n) :
    Rational.Small β m B u v := by
  have p := h.positive.le
  have b : ρ^n ≤ β^m :=
    (pow_le_pow_of_le_one p h.high le).trans (by
      rw [pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg p L) w _)
  have e := mul_le_mul_of_nonneg_left b k
  exact ⟨s.re.trans e, (mul_le_mul_of_nonneg_right h.imag (norm_nonneg _)).trans
    (s.im.trans e)⟩

variable [CompleteSpace V] {f : ℝ → V}

theorem shift_affine (ha : 0 < a) (h : Radius a z c β ρ)
    (b : Bound (window a) (n+1) f B)
    (eq : ∀ t ∈ window a, quad z β t • f t = u + (t-z) • v) :
    ∀ t ∈ window a, quad z β t • divided c f t = (v + (z-c) • f c) + (t-z) • (-f c) := by
  have hc := h.center.mem
  have bd := divided_bound ha hc b
  intro x hx
  refine extend_eq (F := fun t ↦ quad z β t • divided c f t)
    (G := fun t ↦ (v + (z-c) • f c) + (t-z) • (-f c))
    ha (finite_singleton c) ?_ hx ?_ ?_
  · intro t ht ne
    apply (smul_right_inj (sub_ne_zero.mpr (show t ≠ c from ne))).mp
    rw [smul_comm (t-c), ← identity ha hc b ht, smul_sub, eq t ht]
    have e : u = quad z β c • f c - (c-z) • v := by rw [eq c hc, add_sub_cancel_right]
    rw [e]
    unfold quad
    module
  · exact (show ContinuousAt (quad z β) x by unfold quad; fun_prop).smul
      (bd.smooth x hx).continuousAt
  · fun_prop

omit [CompleteSpace V] in
theorem unshift_affine (h : Radius a z c β ρ)
    (eq : ∀ t ∈ window a, quad z β t • f t = u + (t-z) • v) (K : ℝ)
    (s : Rational.Small ρ n K (v + (z-c) • f c) (-f c)) :
    Rational.Small ρ (n+1) (2*K) u v := by
  have e : (z-c) • (v + (z-c) • f c) - β^2 • (-f c) = u := by
    have atc := eq c h.center.mem
    calc
      _ = quad z β c • f c - (c-z) • v := by unfold quad; module
      _ = u := by rw [atc, add_sub_cancel_right]
  have t := h.contract s
  rwa [e, smul_neg, add_neg_cancel_right] at t

theorem small_affine (ha : 0 < a) (h : Radius a z c β ρ)
    (b : Bound (window a) (n+1) f B)
    (eq : ∀ t ∈ window a, quad z β t • f t = u + (t-z) • v) :
    Rational.Small ρ (n+1) (2^(n+1)*(3*B)) u v := by
  have hc := h.center.mem
  induction n generalizing f u v with
  | zero =>
    rw [pow_one]
    apply unshift_affine h eq
    have s := shift_affine ha h b eq c hc
    have k := value b hc
    have l : ‖quad z β c • divided c f c‖ ≤ 2*B := by
      have d := value (divided_bound ha hc b) hc
      rw [norm_smul, Real.norm_of_nonneg (quad_pos z h.pos c).le]
      have top : quad z β c ≤ 2 := by
        unfold quad
        have r := h.center.gap
        have p := h.pos
        nlinarith [sq_abs (z-c), h.imag, h.high, abs_nonneg (z-c)]
      exact mul_le_mul top d (norm_nonneg _) (by norm_num)
    have g : ‖(c-z) • (-f c)‖ ≤ B := by
      rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_sub_comm]
      exact (mul_le_of_le_one_left (norm_nonneg _) h.center.gap).trans k
    rw [s] at l
    constructor
    · rw [pow_zero, mul_one]
      have le := norm_sub_le (v + (z-c) • f c + (c-z) • (-f c)) ((c-z) • (-f c))
      rw [add_sub_cancel_right] at le
      linarith
    rw [norm_neg, pow_zero, mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.high).trans (by linarith [b.jets.1])
  | succ n ih =>
    have low := ih (divided_bound ha hc b) (shift_affine ha h b eq)
    rw [pow_succ' _ (n+1), mul_assoc]
    exact unshift_affine h eq _ low

end Submersion.Interval.Fractions
