module

public import Submersion.Factorization.Rapid
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# A common smooth flat divisor

One positive punctured divisor works for a countable family of smooth-flat
functions and for every power of the divisor. Differentiating an auxiliary
family indexed by derivative order and denominator power avoids a choice of
different divisors at successive derivative orders.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization

variable {ι : Type} [Countable ι] [Nonempty ι]

theorem symmetric_denominator {A : ι → ℝ → ℝ} (hA : ∀ i, Rapid (A i)) :
    ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ FlatAt r 0 ∧ (∀ x ≠ 0, 0 < r x) ∧
      ∀ i (s : ℕ), Rapid (fun x ↦ A i x / r x ^ s) := by
  obtain ⟨e, he⟩ := exists_surjective_nat (ι × Bool)
  let B (z : ι × Bool) (t : ℝ) := A z.1 (if z.2 then t else -t)
  have neg : Tendsto (fun x : ℝ ↦ -x) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).neg
  have small (n : ℕ) : Small (B (e n)) := by
    intro N
    filter_upwards [self_mem_nhdsWithin, (hA (e n).1 N).filter_mono nhdsWithin_le_nhds,
      (neg.eventually (hA (e n).1 N)).filter_mono nhdsWithin_le_nhds] with t ht hp hm
    have pos : 0 < t := ht
    unfold B
    split
    · simpa [Real.norm_eq_abs, abs_of_pos pos] using hp
    · simpa [Real.norm_eq_abs, abs_of_pos pos] using hm
  obtain ⟨u, hu, flat, zero, pos, quot⟩ := slow_denominator _ small
  have hn := hu.comp (contDiff_id (𝕜 := ℝ) (E := ℝ)).neg
  have bound (z : ι × Bool) (s : ℕ) : Small (fun t ↦ B z t / u t ^ s) := by
    obtain ⟨n, rfl⟩ := he z
    exact quot n s
  refine ⟨fun x ↦ u x + u (-x), hu.add hn, ?_, ?_, ?_⟩
  · intro k
    rw [iteratedDeriv_fun_add (hu.contDiffAt.of_le (by simp))
      (show ContDiffAt ℝ k (fun x ↦ u (-x)) 0 from hn.contDiffAt.of_le (by simp))]
    simp only [iteratedDeriv_comp_neg, neg_zero, flat k, smul_zero, add_zero]
  · intro x hx
    change 0 < u x + u (-x)
    rcases lt_or_gt_of_ne hx with lt | gt
    · rw [zero x lt.le, zero_add]
      exact pos _ (neg_pos.mpr lt)
    · rw [zero _ (neg_nonpos.mpr gt.le), add_zero]
      exact pos x gt
  · intro i s N
    filter_upwards [eventually_nhdsWithin_iff.mp (bound (i, true) s N),
      neg.eventually (eventually_nhdsWithin_iff.mp (bound (i, false) s N))] with t hp hm
    rcases lt_trichotomy t 0 with lt | rfl | gt
    · rw [zero t lt.le, zero_add, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg lt]
      simpa [B] using hm (neg_pos.mpr lt)
    · simp [(hA i).zero]
    · rw [zero _ (neg_nonpos.mpr gt.le), add_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos gt]
      simpa [B] using hp gt

/-- Simultaneous scalar flat division, including the stronger assertion with
all powers. Division at zero has value zero. -/
theorem flat_division {I : Set ℝ} (op : IsOpen I) (h0 : 0 ∈ I) {f : ι → ℝ → ℝ}
    (smooth : ∀ i, ContDiffOn ℝ ∞ (f i) I) (flat : ∀ i, FlatAt (f i) 0) :
    ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ FlatAt r 0 ∧ (∀ x ≠ 0, 0 < r x) ∧
      ∀ i (s : ℕ), ContDiffOn ℝ ∞ (fun x ↦ f i x / r x ^ s) I ∧
        FlatAt (fun x ↦ f i x / r x ^ s) 0 := by
  obtain ⟨r, hr, fr, pos, hQ⟩ := symmetric_denominator
    (A := fun z : ι × ℕ ↦ iteratedDeriv z.2 (f z.1))
    (fun z ↦ rapid_jet op h0 (smooth _) (flat _) _)
  let Q (i : ι) (j s : ℕ) (x : ℝ) := iteratedDeriv j (f i) x / r x ^ s
  have rapid (i j s) : Rapid (Q i j s) := hQ (i, j) s
  have dr : ContDiffOn ℝ ∞ (deriv r) I := hr.contDiffOn.deriv_of_isOpen op (by simp)
  have diff (i j s) (x : ℝ) (hx : x ∈ I) : HasDerivAt (Q i j s)
      (Q i (j+1) s x - s * (deriv r x * Q i j (s+1) x)) x := by
    by_cases hx0 : x = 0
    · subst x
      rw [(rapid _ _ _).zero, (rapid _ _ _).zero, mul_zero, mul_zero, sub_zero]
      exact (rapid i j s).hasDerivAt
    · have hn := (pos x hx0).ne'
      have d := ((smooth_jet op (smooth i) j).contDiffAt
        (op.mem_nhds hx)).differentiableAt (by simp)
      have dp := (hr.differentiable (by simp) x).hasDerivAt.fun_pow s
      unfold Q
      rw [iteratedDeriv_succ]
      convert d.hasDerivAt.fun_div dp (pow_ne_zero s hn) using 1
      cases s with
      | zero => simp
      | succ s =>
        rw [Nat.succ_sub_one]
        simp only [pow_succ]
        field_simp
  have reg (i j s) : ContDiffOn ℝ ∞ (Q i j s) I := by
    apply contDiffOn_infty.mpr
    intro m
    induction m generalizing i j s with
    | zero =>
      have d : DifferentiableOn ℝ (Q i j s) I := fun x hx ↦
        (diff i j s x hx).differentiableAt.differentiableWithinAt
      simpa using d.continuousOn
    | succ m ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen op]
      refine ⟨fun x hx ↦ (diff i j s x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact ((ih i (j+1) s).sub (contDiffOn_const.mul
        ((dr.of_le (by simp)).mul (ih i j (s+1))))).congr fun x hx ↦ (diff i j s x hx).deriv
  have jets (i j s) : FlatAt (Q i j s) 0 := by
    intro k
    induction k generalizing j s with
    | zero => simpa using (rapid i j s).zero
    | succ k ih =>
      have eq : deriv (Q i j s) =ᶠ[𝓝 0]
          (fun x ↦ Q i (j+1) s x - s * (deriv r x * Q i j (s+1) x)) :=
        (op.eventually_mem h0).mono fun x hx ↦ (diff i j s x hx).deriv
      have d := (dr.contDiffAt (op.mem_nhds h0)).of_le (show (k : WithTop ℕ∞) ≤ ∞ by simp)
      have h (a b) := ((reg i a b).contDiffAt (op.mem_nhds h0)).of_le
        (show (k : WithTop ℕ∞) ≤ ∞ by simp)
      rw [iteratedDeriv_succ', eq.iteratedDeriv_eq,
        iteratedDeriv_fun_sub (h _ _) (contDiffAt_const.mul (d.mul (h _ _))),
        iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul d (h _ _)]
      have vanish (n : ℕ) : iteratedDeriv n (deriv r) 0 = 0 := by
        rw [← iteratedDeriv_succ', fr]
      simp [vanish, ih]
  refine ⟨r, hr, fr, pos, fun i s ↦ ?_⟩
  simpa only [Q, iteratedDeriv_zero] using And.intro (reg i 0 s) (jets i 0 s)

end Submersion.Factorization
