module

public import Submersion.Factorization.ScalarAux.Peano
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Curves on the rescaled transition region

The radius is signed. All estimates take place at a fixed profile
coordinate, with a compact auxiliary parameter allowing both choices
of direction in the transition.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.ScalarAux

open Asymptotics

abbrev Point := ℝ × ℂ × ℝ

def moving (z : ℝ) (m : ℕ) (R : ℝ → ℂ) (g : ℝ → ℝ) (A : Point → ℂ)
    (r : ℝ) (y : ℂ) (s : ℝ) : ℂ :=
  A (r, y, s) * ((r^m)⁻¹ • R (z + r * g s))

def along (A : Point → ℂ) (q : Point) : ℂ := fderiv ℝ A q (0, 0, 1)

def weighted (g : ℝ → ℝ) (A : Point → ℂ) (q : Point) : ℂ :=
  A q * Complex.ofReal (deriv g q.2.2)

variable {R : ℝ → ℂ} {g : ℝ → ℝ} {A : Point → ℂ} {m : ℕ} {r z s : ℝ} {y : ℂ}

theorem moving_regular (u : ContDiff ℝ m R) (h : ContDiff ℝ ∞ g)
    (a : ContDiffAt ℝ ∞ A (r, y, s)) :
    ContDiffAt ℝ m (moving z m R g A r y) s := by
  have b : ContDiffAt ℝ ∞ (fun t ↦ A (r, y, t)) s :=
    a.comp s (f := fun t ↦ (r, y, t)) (by fun_prop)
  have w : ContDiff ℝ m (fun t ↦ z + r * g t) :=
    contDiff_const.add (contDiff_const.mul (h.of_le (by simp)))
  exact (b.of_le (by simp)).mul ((u.comp w).contDiffAt.const_smul _)

theorem along_regular {q : Point} (a : ContDiffAt ℝ ∞ A q) :
    ContDiffAt ℝ ∞ (along A) q :=
  (a.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem weighted_regular {q : Point} (a : ContDiffAt ℝ ∞ A q) (h : ContDiff ℝ ∞ g) :
    ContDiffAt ℝ ∞ (weighted g A) q := by
  have d := (contDiff_infty_iff_deriv.mp h).2
  exact a.mul (Complex.ofRealCLM.contDiff.comp
    (d.comp (contDiff_snd.comp contDiff_snd))).contDiffAt

theorem moving_derivative (u : ContDiff ℝ (↑(m+1)) R) (h : ContDiff ℝ ∞ g)
    (a : ContDiffAt ℝ ∞ A (r, y, s)) (ne : r ≠ 0) :
    deriv (moving z (m+1) R g A r y) s =
      moving z (m+1) R g (along A) r y s + moving z m (deriv R) g (weighted g A) r y s := by
  have du := u.differentiable (by simp)
  have b : HasDerivAt (fun t ↦ A (r, y, t)) (along A (r, y, s)) s :=
    (a.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s r).prodMk ((hasDerivAt_const s y).prodMk (hasDerivAt_id' s)))
  have c := (((h.differentiable (by simp) s).hasDerivAt).const_mul r).const_add z
  have d := ((du _).hasDerivAt.scomp s c).const_smul (r^(m+1))⁻¹
  refine (b.mul d).deriv.trans ?_
  unfold moving weighted
  simp only [Function.comp_apply, Pi.smul_apply, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_pow, pow_succ]
  have nr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ne
  field_simp

theorem scaled_limit (v : Vanishes m z R) (h : ContDiff ℝ ∞ g) (s : ℝ) (y : ℂ) :
    Tendsto (fun q : Point ↦ (q.1^m)⁻¹ • R (z + q.1 * g q.2.2))
      (𝓝 (0, y, s)) (𝓝 0) := by
  let f (q : Point) := z + q.1 * g q.2.2
  have w : Continuous f := by have := h.continuous; unfold f; fun_prop
  have l : Tendsto f (𝓝 (0, y, s)) (𝓝 z) := by simpa [f] using w.tendsto (0,y,s)
  let K := ‖g s‖^m + 1
  have pos : 0 < K := by unfold K; positivity
  have near : ∀ᶠ q : Point in 𝓝 (0,y,s), ‖g q.2.2‖^m < K :=
    (((h.continuous.comp (continuous_snd.comp continuous_snd)).norm.pow m).continuousAt
      ).eventually (gt_mem_nhds (lt_add_one _))
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [near, l.eventually (Asymptotics.IsLittleO.def v (div_pos ep pos))]
    with q hq bound
  rw [dist_zero_right]
  by_cases ne : q.1 = 0
  · by_cases zero : m = 0
    · subst m
      simp [f, ne] at bound ⊢
      have k : K = 2 := by norm_num [K]
      rw [k] at bound
      exact bound.trans_lt (half_lt_self ep)
    · simp [ne, zero, ep]
  rw [norm_smul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr (pow_ne_zero m ne))]
  rw [show f q - z = q.1 * g q.2.2 by unfold f; ring, norm_pow, norm_mul, mul_pow,
    mul_left_comm] at bound
  rw [norm_pow]
  exact bound.trans_lt (mul_lt_mul_of_pos_left
    ((mul_lt_mul_of_pos_left hq (div_pos ep pos)).trans_eq (div_mul_cancel₀ _ pos.ne'))
    (pow_pos (norm_pos_iff.mpr ne) _))

end Submersion.Factorization.ScalarAux
