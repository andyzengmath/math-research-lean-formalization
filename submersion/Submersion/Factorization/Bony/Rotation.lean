module

public import Submersion.Factorization.Bony.Collar

/-!
# Rotating a lift to the canonical direction on a smaller collar

A fixed fraction of the scale suffices for every transition. At
weight one the output depends solely on the input norm.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Bony

open Submersion.Interval.Windows

variable {n M : ℕ} {A R ε z x : ℝ} {F : ℝ → ℂ} {f : ℝ → ℝ}

theorem rotate_off (p : 0 < R) (pe : 0 < ε) (far : ε*R/2 ≤ dist x z) (M : ℕ)
    (F : ℝ → ℂ) : rotate M R ε z F x = F x := by
  rw [rotate, Pi.smul_apply, Function.comp_apply, params,
    (weights_off (mul_pos pe p) far).2, turn_zero, raw, Pi.smul_apply,
    smul_inv_smul₀ (pow_ne_zero _ p.ne')]

theorem rotate_center (p : 0 < R) (one : near z (ε*R) x = 1)
    (v : LiftAt f n M A R F x) : rotate M R ε z F x = (√(f x) : ℂ) := by
  rw [rotate, Pi.smul_apply, Function.comp_apply, params, one, turn_one,
    raw_norm p, Complex.real_smul, ← Complex.ofReal_mul, mul_inv_cancel_left₀
      (pow_ne_zero _ p.ne'), ← v.square, Real.sqrt_sq (norm_nonneg _)]

theorem fraction (a : 0 ≤ A) {c : ℝ} (p : 0 < c) :
    ∃ ε ∈ Ioc (0:ℝ) (1/2), A*ε ≤ c/2 := by
  let ε := min (1/2) (c/2/(A+1))
  have pos : 0 < ε := by unfold ε; positivity
  have le : ε ≤ c/2/(A+1) := min_le_right _ _
  refine ⟨ε, ⟨pos, min_le_left _ _⟩, ?_⟩
  linarith only [pos, (le_div_iff₀ (by positivity : 0 < A+1)).mp le]

theorem rotation (pn : 1 ≤ n) (le : n ≤ M) (a : 0 ≤ A) {c : ℝ} (pc : 0 < c) :
    ∃ ε ∈ Ioc (0:ℝ) (1/2), ∃ B : ℝ, 0 ≤ B ∧
    ∀ {R z x : ℝ} {f : ℝ → ℝ} {F : ℝ → ℂ}, 0 < R → c*R^M ≤ √(f z) →
      (∀ y, dist y z < ε*R → LiftAt f n M A R F y) → dist x z < ε*R →
      LiftAt f n M B R (rotate M R ε z F) x := by
  obtain ⟨ε, e, small⟩ := fraction a pc
  have pe := e.1
  have half : 0 < c/2 := by positivity
  obtain ⟨W, w⟩ := profiles n
  obtain ⟨K, k, outer⟩ := compact_composition (region_compact A (c/2))
    (region_smooth half A) n (max W (max A Real.pi))
  refine ⟨ε, e, K*(ε⁻¹)^n, by positivity, ?_⟩
  intro R z x f F p b good hx
  have mem := params_region a p pe small pn le b good hx
  have data := params_scaled a p e le w (good x hx) hx
  have sm := params_smooth (good x hx) z ε
  have value := outer (by positivity : 0 ≤ (ε*R)⁻¹) mem sm data
  have reg := (region_smooth half A _ mem).comp x sm
  refine ⟨reg.const_smul (R^M), ?_, ?_⟩
  · rw [rotate, Pi.smul_apply, Function.comp_apply, norm_smul, turn_norm mem.1.1
      (half.trans_le mem.2)]
    change (‖R^M‖ * ‖raw M R F x‖)^2 = _
    rw [raw_norm p, Real.norm_of_nonneg (by positivity), mul_inv_cancel_left₀
      (pow_ne_zero _ p.ne'), (good x hx).square]
  intro i hi
  rw [rotate, iteratedDeriv_const_smul (reg.of_le (by simp)), norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ R^M)]
  refine (mul_le_mul_of_nonneg_left (value _ hi) (pow_nonneg p.le M)).trans ?_
  rw [mul_inv, mul_pow, pow_sub₀ R p.ne' (hi.trans le)]
  have l : 1 ≤ ε⁻¹ := one_le_inv₀ pe |>.mpr (by linarith [e.2])
  calc
    _ = K*(ε⁻¹)^i * (R^M/R^i) := by rw [inv_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l hi) k) (by positivity)

end Submersion.Factorization.Bony
