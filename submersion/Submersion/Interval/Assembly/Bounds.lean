module

public import Submersion.Factorization.Cutoffs

/-!
# Uniform bounds for products with shell cutoffs

In the image theorem the estimate constant must precede the input curve,
its zero set, the radii and the Hilbert space. The scalar estimates for a
fixed distance need this additional uniformity. We also include index zero.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Function Real
open scoped ContDiff

namespace Submersion.Interval.Assembly

open Factorization

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem next_bound {f : ℝ → V} {x d A : ℝ} {j : ℕ} (p : 0 < d)
    (h : ‖iteratedDeriv (j+1) f x‖ * d ^ (j+1) ≤ A) :
    ‖iteratedDeriv j (deriv f) x‖ * d ^ j ≤ A / d := by
  rw [le_div_iff₀ p, mul_assoc, ← pow_succ, ← iteratedDeriv_succ']
  exact h

/-- Weighted Leibniz bound with a normed vector target. -/
theorem weighted_smul {f : ℝ → ℝ} {g : ℝ → V} {x d A B : ℝ} (p : 0 < d) {n : ℕ}
    (sf : ContDiffAt ℝ n f x) (sg : ContDiffAt ℝ n g x)
    (hf : ∀ j ≤ n, ‖iteratedDeriv j f x‖ * d ^ j ≤ A)
    (hg : ∀ j ≤ n, ‖iteratedDeriv j g x‖ * d ^ j ≤ B) :
    ‖iteratedDeriv n (fun t ↦ f t • g t) x‖ * d ^ n ≤ 2 ^ n * A * B := by
  induction n generalizing f g A B with
  | zero =>
    have ha : ‖f x‖ ≤ A := by simpa using hf 0 le_rfl
    have hb : ‖g x‖ ≤ B := by simpa using hg 0 le_rfl
    simpa [norm_smul] using mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)
  | succ n ih =>
    have s := sf.of_le (show (n : WithTop ℕ∞) ≤ ↑(n+1) by simp)
    have t := sg.of_le (show (n : WithTop ℕ∞) ≤ ↑(n+1) by simp)
    have df : ContDiffAt ℝ n (deriv f) x := sf.derivWithin (by simp)
    have dg : ContDiffAt ℝ n (deriv g) x := sg.derivWithin (by simp)
    have eq : deriv (fun y ↦ f y • g y) =ᶠ[𝓝 x]
        (fun y ↦ f y • deriv g y + deriv f y • g y) := by
      filter_upwards [sf.eventually (by simp), sg.eventually (by simp)] with y u v
      exact deriv_fun_smul (u.differentiableAt (by simp)) (v.differentiableAt (by simp))
    have left := ih s dg (fun j h ↦ hf j (by omega))
      (fun j h ↦ next_bound p (hg (j+1) (by omega)))
    have right := ih df t (fun j h ↦ next_bound p (hf (j+1) (by omega)))
      (fun j h ↦ hg j (by omega))
    rw [iteratedDeriv_succ', eq.iteratedDeriv_eq,
      iteratedDeriv_fun_add (f := fun y ↦ f y • deriv g y)
        (g := fun y ↦ deriv f y • g y) (s.smul dg) (df.smul t), pow_succ d, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right ?_ p.le).trans_eq
      (show (2^n*A*(B/d) + 2^n*(A/d)*B) * d = 2^(n+1)*A*B by
        rw [pow_succ]
        field_simp
        ring)
    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg p.le n)).trans ?_
    rw [add_mul]
    exact add_le_add left right

private theorem uniform_profile (n : ℕ) (f : ℝ → ℝ) (sf : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : Gaps) (j : ℕ), j ≤ n →
      ∀ c ≥ 0, ∀ x ∉ D.zeros, c * D.distance x ≤ 8 →
      ‖iteratedDeriv j (fun y ↦ f (c * D.distance y)) x‖ * D.distance x ^ j ≤ C := by
  induction n generalizing f with
  | zero =>
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 8)).exists_bound_of_continuousOn
      sf.continuous.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun D j hj c hc x _ h ↦ ?_⟩
    simpa only [show j = 0 by omega, iteratedDeriv_zero, pow_zero, mul_one] using
      (hC (c * D.distance x) ⟨mul_nonneg hc (D.nonneg x), h⟩).trans (le_max_left C 0)
  | succ n ih =>
    obtain ⟨K, k, low⟩ := ih f sf
    have sd := (contDiff_infty_iff_deriv.mp sf).2
    obtain ⟨A, pos, higher⟩ := ih (deriv f) sd
    refine ⟨max K (2^n*A*2*8), k.trans (le_max_left _ _), ?_⟩
    intro D j hj c hc x hx h
    rcases Nat.eq_or_lt_of_le hj with rfl | lt
    · refine le_max_of_le_right ?_
      let g (y : ℝ) := deriv f (c * D.distance y)
      let b (y : ℝ) := c * deriv D.distance y
      have eq : deriv (fun t ↦ f (c * D.distance t)) =ᶠ[𝓝 x] (fun y ↦ g y • b y) := by
        filter_upwards [D.closed.isOpen_compl.eventually_mem hx] with y hy
        have dy := ((D.smooth hy).differentiableAt (by simp)).hasDerivAt.const_mul c
        exact ((sf.differentiable (by simp) _).hasDerivAt.comp y dy).deriv
      have sb : ContDiffAt ℝ n b x :=
        contDiffAt_const.mul ((D.smooth hx).derivWithin (by simp))
      have sg : ContDiffAt ℝ n g x :=
        (sd.of_le (by simp)).contDiffAt.comp x
          (contDiffAt_const.mul ((D.smooth hx).of_le (by simp)))
      have bd (j : ℕ) (_ : j ≤ n) : ‖iteratedDeriv j b x‖ * D.distance x ^ j ≤ c*2 := by
        unfold b
        rw [iteratedDeriv_const_mul_field, norm_mul, Real.norm_of_nonneg hc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (D.derivative_bound j hx) hc
      rw [iteratedDeriv_succ', eq.iteratedDeriv_eq, pow_succ, ← mul_assoc]
      have w := weighted_smul (D.pos hx) sg sb (fun j l ↦ higher D j l c hc x hx h) bd
      refine (mul_le_mul_of_nonneg_right w (D.nonneg x)).trans ?_
      rw [show 2^n*A*(c*2)*D.distance x = 2^n*A*2*(c*D.distance x) by ring]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    · exact le_max_of_le_left (low D j (Nat.le_of_lt_succ lt) c hc x hx h)

private theorem uniform_wave (n : ℕ) (f : ℝ → ℝ) (sf : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : Gaps) (R : Radii) k, ∀ x ∉ D.zeros, ∀ j ≤ n,
      ‖iteratedDeriv j (fun y ↦ f ((D.shells R).angle k y)) x‖ * D.distance x ^ j ≤ C := by
  let wave (t : ℝ) := f (π / 2 * smoothTransition (t-5))
  have sw : ContDiff ℝ ∞ wave :=
    sf.comp (contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
  obtain ⟨C, p, bound⟩ := uniform_profile n wave sw
  let A := max (max C ‖f (π/2)‖) ‖f 0‖
  have pa : 0 ≤ A := (norm_nonneg _).trans (le_max_right _ _)
  refine ⟨A, pa, ?_⟩
  rintro D R (_ | k) x hx j hj
  · change ‖iteratedDeriv j (fun _ : ℝ ↦ f 0) x‖ * D.distance x ^ j ≤ A
    rw [iteratedDeriv_const]
    split
    · subst j
      rw [pow_zero, mul_one]
      exact le_max_right _ _
    · simpa using pa
  by_cases h : 8 / R.r k * D.distance x ≤ 8
  · have eq : (fun y ↦ f ((D.shells R).angle (k+1) y)) =
        (fun y ↦ wave (8 / R.r k * D.distance y)) := by
      funext y
      simp only [wave, Shells.angle, Gaps.shells, div_mul_eq_mul_div]
    rw [eq]
    exact (bound D j hj _ (div_nonneg (by norm_num) (R.pos k).le) x hx h).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · have hi : 3 * R.r k / 4 < D.distance x := by
      rw [div_mul_eq_mul_div, not_le, lt_div_iff₀ (R.pos k)] at h
      linarith [R.pos k]
    have eq : (fun y ↦ f ((D.shells R).angle (k+1) y)) =ᶠ[𝓝 x] (fun _ ↦ f (π/2)) := by
      filter_upwards [D.continuous.continuousAt.eventually (lt_mem_nhds hi)] with t ht
      rw [(D.shells R).large (le_of_lt ht)]
    rw [eq.iteratedDeriv_eq, iteratedDeriv_const]
    split
    · subst j
      rw [pow_zero, mul_one]
      exact (le_max_right _ _).trans (le_max_left _ _)
    · simpa using pa

theorem uniform_cutoff (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : Gaps) (R : Radii) k, ∀ x ∉ D.zeros, ∀ j ≤ n,
      ‖iteratedDeriv j ((D.shells R).cutoff k) x‖ * D.distance x ^ j ≤ C := by
  obtain ⟨A, pa, ha⟩ := uniform_wave n cos contDiff_cos
  obtain ⟨B, pb, hb⟩ := uniform_wave n sin contDiff_sin
  refine ⟨2^n*A*B, by positivity, ?_⟩
  intro D R k x hx j hj
  have s (l) : ContDiffAt ℝ j ((D.shells R).angle l) x := by
    cases l with
    | zero => exact contDiffAt_const
    | succ l =>
      exact contDiffAt_const.mul (smoothTransition.contDiff.contDiffAt.comp x
        (((contDiffAt_const.mul ((D.smooth hx).of_le (by simp))).div_const _).sub contDiffAt_const))
  have est := weighted_smul (D.pos hx) (s k).cos (s (k+1)).sin
    (fun i hi ↦ ha D R k x hx i (hi.trans hj)) (fun i hi ↦ hb D R (k+1) x hx i (hi.trans hj))
  exact est.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hj) pa) pb)

end Submersion.Interval.Assembly
