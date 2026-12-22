module

public import Submersion.Factorization.Compression.Unit
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Module

/-!
# Jet comparison for scalar multiples of the internal curve

For each row the only free term in the acceleration norm is the
squared acceleration of the internal unit curve times the squared
row coefficient.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Compression

open scoped InnerProductSpace

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {q : ℝ → H} {u : ℝ → K} {I : Set ℝ} {h w : ℝ → ℝ} {x : ℝ}

theorem Motion.pair (d : Motion I q h) (hx : x ∈ I) (a b : ℝ) :
    ‖a • q x + b • deriv q x‖^2 = a^2 + b^2 * h x^2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, d.tangent hx]
  simp only [norm_smul, d.unit x hx, Real.norm_eq_abs, mul_pow, sq_abs, d.speed _ hx]
  ring

theorem Motion.triple (d : Motion I q h) (hx : x ∈ I) (a b c : ℝ) :
    ‖a • q x + b • deriv q x + c • deriv (deriv q) x‖^2 =
      a^2 + b^2 * h x^2 + 2*c*(b*h x*deriv h x - a*h x^2) +
      c^2 * ‖deriv (deriv q) x‖^2 := by
  rw [norm_add_sq_real, d.pair hx, real_inner_smul_right, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, d.radial hx, d.mixed hx,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem UnitCurve.first (d : UnitCurve I q) (hx : x ∈ I) (s : ContDiffOn ℝ 2 w I) :
    deriv (w • q) x = deriv w x • q x + w x • deriv q x := by
  have dw := (s.differentiableOn (by simp)).differentiableAt (d.op.mem_nhds hx)
  exact (dw.hasDerivAt.smul (d.dq hx)).deriv.trans (add_comm _ _)

theorem UnitCurve.second (d : UnitCurve I q) (hx : x ∈ I) (s : ContDiffOn ℝ 2 w I) :
    deriv (deriv (w • q)) x =
      deriv (deriv w) x • q x + (2*deriv w x) • deriv q x + w x • deriv (deriv q) x := by
  have eq : deriv (w • q) =ᶠ[𝓝 x] fun t ↦ deriv w t • q t + w t • deriv q t :=
    (d.op.eventually_mem hx).mono fun _ ht ↦ d.first ht s
  have dw := ((s.contDiffAt (d.op.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have r : ContDiffOn ℝ 1 (deriv w) I := s.deriv_of_isOpen d.op (by norm_num)
  have ddw := ((r.contDiffAt (d.op.mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt
  rw [eq.deriv_eq, ((ddw.fun_smul (d.dq hx)).fun_add (dw.fun_smul (d.ddq hx))).deriv]
  module

structure Compares (v : ℝ → H) (f : ℝ → K) (x : ℝ) : Prop where
  value : ‖f x‖ = ‖v x‖
  first : ‖deriv f x‖ = ‖deriv v x‖
  second : ‖deriv (deriv f) x‖ ≤ ‖deriv (deriv v) x‖

theorem compare_row (d : Motion I q h) (e : Motion I u h) (hx : x ∈ I)
    (s : ContDiffOn ℝ 2 w I)
    (b : ‖deriv (deriv u) x‖^2 ≤ ‖deriv (deriv q) x‖^2) :
    Compares (w • q) (w • u) x := by
  constructor
  · rw [Pi.smul_apply', Pi.smul_apply', norm_smul, norm_smul, e.unit _ hx, d.unit _ hx]
  · apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
    rw [e.first hx s, d.first hx s, d.pair hx, e.pair hx]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [e.second hx s, d.second hx s, e.triple hx, d.triple hx]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left b (sq_nonneg _))

end Submersion.Factorization.Compression
