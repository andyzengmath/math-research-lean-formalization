module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

/-!
# Derivatives of ordered products

The factors of a kernel word may take values in a noncommutative algebra.
Splitting off the first factor keeps their order fixed. The binomial theorem
sums the bounds from the Leibniz rule.
-/

open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel

variable {E A : Type*} {N : ℕ}

/-- Multiply the factors in increasing index order, with empty product `1`. -/
def orderedProduct [Monoid A] (f : Fin N → E → A) (x : E) : A :=
  (List.ofFn fun i => f i x).prod

private theorem orderedProduct_zero [Monoid A] (f : Fin 0 → E → A) :
    orderedProduct f = fun _ => 1 := by
  funext x
  simp [orderedProduct]

private theorem orderedProduct_succ [Monoid A] (f : Fin (N + 1) → E → A) :
    orderedProduct f = fun x => f 0 x * orderedProduct (fun i : Fin N => f i.succ) x := by
  funext x
  simp [orderedProduct]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing A] [NormedAlgebra ℝ A]
    {f : Fin N → E → A} {U : Set E}

theorem contDiffOn_orderedProduct (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) :
    ContDiffOn ℝ ∞ (orderedProduct f) U := by
  induction N with
  | zero =>
    rw [orderedProduct_zero]
    exact contDiffOn_const
  | succ N ih =>
    rw [orderedProduct_succ]
    exact (hf 0).mul (ih fun i => hf i.succ)

/-- A common bound through order `m` gives polynomial growth in the word length
times `R ^ N`. The factor `‖1‖` accounts for the empty product. -/
theorem norm_iteratedFDeriv_orderedProduct {x : E} {m : ℕ} {R : ℝ}
    (hU : IsOpen U) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) (hx : x ∈ U) (hR : 0 ≤ R)
    (hb : ∀ i, ∀ j ≤ m, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ R) :
    ‖iteratedFDeriv ℝ m (orderedProduct f) x‖ ≤ ‖(1 : A)‖ * (1 + (N : ℝ)) ^ m * R ^ N := by
  induction N generalizing m with
  | zero =>
    rw [orderedProduct_zero]
    cases m with
    | zero => simp
    | succ m => simp [iteratedFDeriv_succ_const]
  | succ N ih =>
    have hg : ∀ i : Fin N, ContDiffOn ℝ ∞ (f i.succ) U := fun i => hf i.succ
    rw [orderedProduct_succ, ← iteratedFDerivWithin_of_isOpen m hU hx]
    refine le_trans (norm_iteratedFDerivWithin_mul_le (hf 0)
      (contDiffOn_orderedProduct hg) hU.uniqueDiffOn hx (by simp)) ?_
    rw [Nat.cast_succ, add_comm (N : ℝ) 1, add_pow 1 (1 + (N : ℝ)) m,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [iteratedFDerivWithin_of_isOpen j hU hx, iteratedFDerivWithin_of_isOpen (m - j) hU hx]
    have hhead := hb 0 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have htail := ih (m := m - j) hg fun i k hk => hb i.succ k (hk.trans (Nat.sub_le m j))
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hhead (Nat.cast_nonneg (m.choose j)))
      htail (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [one_pow, one_mul, pow_succ]
    ac_rfl

end GlobalResolutions.Kernel
