module

public import Submersion.Factorization.ScalarAux.Order
public import Mathlib.Analysis.Calculus.Taylor

/-!
# Smooth local factors with matching jets

Strip common linear factors only while a derivative is available. At
an order deeper than the available jet use the smooth signed root.
At a nonzero value normalize the Taylor polynomial. In both cases the
error is little-o at the requested order.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.ScalarAux

open Asymptotics

variable {l m : ℕ} {z : ℝ} {v H : ℝ → ℂ} {b : ℝ → ℝ}

def model (z : ℝ) (l : ℕ) (H : ℝ → ℂ) (t : ℝ) := (t-z)^l • H t

theorem smooth_model (s : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (model z l H) :=
  ((contDiff_id.sub contDiff_const).pow l).smul s

structure Match (v : ℝ → ℂ) (z : ℝ) (l m : ℕ) (H : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ H
  ne : H z ≠ 0
  size : ∀ᶠ t in 𝓝 z, ‖model z l H t‖ = ‖v t‖
  small : (v - model z l H) =o[𝓝 z] (fun t ↦ (t-z)^m)

theorem normalize_error {a d : ℂ} (ne : d ≠ 0) :
    ‖a - (‖a‖ / ‖d‖) • d‖ ≤ 2 * ‖a-d‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub a d _).trans ?_
  have eq : d - (‖a‖ / ‖d‖) • d = (1 - ‖a‖ / ‖d‖) • d := by rw [sub_smul, one_smul]
  rw [eq, norm_smul, Real.norm_eq_abs,
    ← abs_of_nonneg (norm_nonneg d), ← abs_mul, sub_mul, one_mul,
    abs_of_nonneg (norm_nonneg d), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ne)]
  linarith only [abs_norm_sub_norm_le d a, norm_sub_rev d a]

theorem match_unit (s : ContDiff ℝ m v) (p : Profile v z 0 b) :
    ∃ H, Match v z 0 m H := by
  let P := taylorWithinEval v m univ z
  have sp : ContDiff ℝ ∞ P := by
    change ContDiff ℝ ∞ (fun t ↦ taylorWithinEval v m univ z t)
    simp_rw [taylor_within_apply]
    exact ContDiff.sum fun k _ ↦
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow k)).smul contDiff_const
  have nz : P z ≠ 0 := by
    apply norm_ne_zero_iff.mp
    simpa [P, p.size.self_of_nhds] using p.positive.ne'
  have near := sp.continuous.continuousAt.eventually_ne nz
  obtain ⟨H, sh, e⟩ := smooth_germ (u := fun t ↦ (b t / ‖P t‖) • P t)
    (near.mono fun t h ↦ (p.smooth.contDiffAt.div (sp.contDiffAt.norm ℝ h)
      (norm_ne_zero_iff.mpr h)).smul sp.contDiffAt)
  have eq : ∀ᶠ t in 𝓝 z, H t = (‖v t‖ / ‖P t‖) • P t := by
    filter_upwards [p.size, e] with t ht et
    simpa [ht] using et
  have size : ∀ᶠ t in 𝓝 z, ‖H t‖ = ‖v t‖ := by
    filter_upwards [near, eq] with t h ht
    rw [ht, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]
  refine ⟨H, sh, norm_ne_zero_iff.mp ?_, by simpa [model] using size, ?_⟩
  · rw [size.self_of_nhds]
    simpa [P] using (norm_ne_zero_iff.mpr nz)
  · refine IsBigO.trans_isLittleO (IsBigO.of_bound 2 ?_) (taylor_isLittleO_univ s)
    filter_upwards [near, eq] with t h ht
    simpa [model, ht, P] using normalize_error (a := v t) h

theorem matching (s : ContDiff ℝ m v) (p : Profile v z l b) : ∃ H, Match v z l m H := by
  induction m generalizing l v with
  | zero =>
    cases l with
    | zero => exact match_unit s p
    | succ l =>
      let H (t) : ℂ := b t
      have sh : ContDiff ℝ ∞ H := Complex.ofRealCLM.contDiff.comp p.smooth
      refine ⟨H, sh, Complex.ofReal_ne_zero.mpr p.positive.ne', ?_, ?_⟩
      · filter_upwards [p.size, p.smooth.continuous.continuousAt.eventually
          (lt_mem_nhds p.positive)] with t ht pt
        rw [ht, model, norm_smul, norm_pow, show H t = _ from rfl, Complex.norm_real,
          Real.norm_of_nonneg pt.le]
      · have a : v z = 0 := norm_eq_zero.mp (by simpa using p.size.self_of_nhds)
        simp only [pow_zero, isLittleO_one_iff]
        have c := (s.continuous.sub (smooth_model (z := z) (l := l+1) sh).continuous).tendsto z
        simpa [a, model] using c
  | succ m ih =>
    cases l with
    | zero => exact match_unit s p
    | succ l =>
      obtain ⟨w, sw, pw, ew⟩ := peel s p
      obtain ⟨H, h⟩ := ih sw pw
      have e (t) : model z (l+1) H t = (t-z) • model z l H t := by
        rw [model, pow_succ', mul_smul, model]
      refine ⟨H, h.smooth, h.ne, ?_, IsLittleO.of_bound fun c hc ↦ ?_⟩
      · filter_upwards [h.size] with t ht
        rw [ew, e, norm_smul, norm_smul, ht]
      filter_upwards [h.small.def hc] with t ht
      rw [Pi.sub_apply, ew, e, ← smul_sub, norm_smul, pow_succ', norm_mul, mul_left_comm c]
      exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

end Submersion.Factorization.ScalarAux
