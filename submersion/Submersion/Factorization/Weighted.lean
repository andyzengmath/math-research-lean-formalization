module

public import Submersion.Factorization.Gaps

/-!
# Uniform weighted derivative estimates

The weight at derivative order j is the j-th power of the gap distance.
Each chain-rule step scales the derivative of the distance by at most
a constant. The estimates are independent of the gap and of its length.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Gaps

private theorem deriv_profile (a b : ℝ) :
    deriv (profile a b) = fun t ↦ ((b-t) - (t-a)) / (b-a) := by
  funext x
  have i := hasDerivAt_id' x
  unfold profile
  simpa only [one_mul, mul_neg, mul_one, sub_eq_add_neg] using
    (((i.sub_const a).fun_mul (i.const_sub b)).div_const (b-a)).deriv

private theorem deriv_two (a b : ℝ) :
    deriv (deriv (profile a b)) = fun _ ↦ (-2 : ℝ) / (b-a) := by
  rw [deriv_profile]
  funext x
  have i := hasDerivAt_id' x
  simpa only [show (-1 : ℝ) - 1 = -2 by norm_num] using
    (((i.const_sub b).fun_sub (i.sub_const a)).div_const (b-a)).deriv

variable (D : Gaps)

theorem derivative_bound (j : ℕ) {x : ℝ} (hx : x ∉ D.zeros) :
    ‖iteratedDeriv j (deriv D.distance) x‖ * D.distance x ^ j ≤ 2 := by
  rw [(D.local_profile hx).deriv.iteratedDeriv_eq]
  obtain ⟨l, r⟩ := D.inside hx
  have p := sub_pos.mpr (l.trans r)
  cases j with
  | zero =>
    rw [iteratedDeriv_zero, deriv_profile, pow_zero, mul_one, Real.norm_eq_abs, abs_div,
      abs_of_pos p, div_le_iff₀ p, abs_le]
    constructor <;> linarith
  | succ j =>
    rw [iteratedDeriv_succ', deriv_two, iteratedDeriv_const]
    split
    · subst j
      rw [Real.norm_eq_abs, abs_div, abs_of_pos p, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2),
        pow_one, div_mul_eq_mul_div, div_le_iff₀ p]
      linarith [(D.upper x).1]
    · simp

def productBound (n : ℕ) (A B : ℝ) := ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * A * B

theorem weighted_mul {f g : ℝ → ℝ} {n : ℕ} {x d A B : ℝ} (hd : 0 ≤ d)
    (sf : ContDiffAt ℝ ∞ f x) (sg : ContDiffAt ℝ ∞ g x)
    (hf : ∀ j ≤ n, ‖iteratedDeriv j f x‖ * d ^ j ≤ A)
    (hg : ∀ j ≤ n, ‖iteratedDeriv j g x‖ * d ^ j ≤ B) :
    ‖iteratedDeriv n (fun t ↦ f t * g t) x‖ * d ^ n ≤ productBound n A B := by
  rw [iteratedDeriv_fun_mul (sf.of_le (by simp)) (sg.of_le (by simp))]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hd _)).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have le := Finset.mem_range_succ_iff.mp hj
  have a := hf j le
  have b := hg (n-j) (Nat.sub_le n j)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ = (n.choose j : ℝ) * (‖iteratedDeriv j f x‖ * d ^ j) *
        (‖iteratedDeriv (n-j) g x‖ * d ^ (n-j)) := by
      conv_lhs => rhs; rw [← Nat.add_sub_of_le le, pow_add]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left a (by positivity)) b (by positivity)
      (mul_nonneg (Nat.cast_nonneg _) ((by positivity : 0 ≤ ‖iteratedDeriv j f x‖ * d ^ j).trans a))

/-- A smooth profile rescaled by an arbitrary factor, on the transition region. -/
theorem scaled_bound (n : ℕ) (f : ℝ → ℝ) (sf : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ n, ∀ c ≥ 0, ∀ x ∉ D.zeros, c * D.distance x ≤ 8 →
      ‖iteratedDeriv j (fun y ↦ f (c * D.distance y)) x‖ * D.distance x ^ j ≤ C := by
  induction n generalizing f with
  | zero =>
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 8)).exists_bound_of_continuousOn
      sf.continuous.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun j hj c hc x _ h ↦ ?_⟩
    have j0 : j = 0 := by omega
    simpa only [j0, iteratedDeriv_zero, pow_zero, mul_one] using
      (hC (c * D.distance x) ⟨mul_nonneg hc (D.nonneg x), h⟩).trans (le_max_left C 0)
  | succ n ih =>
    obtain ⟨K, k, low⟩ := ih f sf
    have sd := (contDiff_infty_iff_deriv.mp sf).2
    obtain ⟨A, _, higher⟩ := ih (deriv f) sd
    refine ⟨max K (productBound n A 16), k.trans (le_max_left _ _), ?_⟩
    intro j hj c hc x hx h
    rcases Nat.eq_or_lt_of_le hj with rfl | lt
    · refine le_max_of_le_right ?_
      let g (y : ℝ) := deriv f (c * D.distance y)
      let b (y : ℝ) := c * D.distance x * deriv D.distance y
      have eq : (fun y ↦ deriv (fun t ↦ f (c * D.distance t)) y * D.distance x)
          =ᶠ[𝓝 x] fun y ↦ g y * b y := by
        filter_upwards [D.closed.isOpen_compl.eventually_mem hx] with y hy
        have dy := ((D.smooth hy).differentiableAt (by simp)).hasDerivAt.const_mul c
        have e := ((sf.differentiable (by simp) _).hasDerivAt.comp y dy).deriv
        change deriv (f ∘ (fun t ↦ c * D.distance t)) y * D.distance x = _
        rw [e]
        unfold g b
        ring
      have sb : ContDiffAt ℝ ∞ b x :=
        contDiffAt_const.mul ((D.smooth hx).derivWithin (by simp))
      have sg : ContDiffAt ℝ ∞ g x :=
        sd.contDiffAt.comp x (contDiffAt_const.mul (D.smooth hx))
      have bd (j : ℕ) (_ : j ≤ n) : ‖iteratedDeriv j b x‖ * D.distance x ^ j ≤ 16 := by
        unfold b
        rw [iteratedDeriv_const_mul_field, norm_mul,
          Real.norm_of_nonneg (mul_nonneg hc (D.nonneg x)), mul_assoc]
        exact (mul_le_mul h (D.derivative_bound j hx)
          (mul_nonneg (norm_nonneg _) (pow_nonneg (D.nonneg x) _)) (by norm_num)).trans_eq
          (by norm_num)
      rw [iteratedDeriv_succ', pow_succ', ← mul_assoc]
      conv_lhs => lhs; rhs; rw [← Real.norm_of_nonneg (D.nonneg x)]
      rw [← norm_mul, ← iteratedDeriv_mul_const_field, eq.iteratedDeriv_eq]
      exact weighted_mul (D.nonneg x) sg sb (fun j hj ↦ higher j hj c hc x hx h) bd
    · exact le_max_of_le_left (low j (Nat.le_of_lt_succ lt) c hc x hx h)

end Submersion.Factorization.Gaps
