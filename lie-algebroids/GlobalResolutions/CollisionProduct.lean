module

public import GlobalResolutions.OrderedLeibniz
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Multiplying the adjacent factors at a collision

A contraction replaces two neighbors by their product in word order.
-/

namespace GlobalResolutions.Kernel

variable {n : ℕ}

private theorem prod_merge {A : Type*} [Monoid A] (i : Fin n) (b : Fin (n + 1) → A) :
    (List.ofFn b).prod = (List.ofFn (i.castSucc.contractNth (· * ·) b)).prod := by
  have h := congrFun (Fin.partialProd_contractNth b i.castSucc) (Fin.last n)
  rw [Function.comp_apply, Fin.succ_castSucc,
    Fin.succAbove_ne_last_last (Fin.castSucc_ne_last _)] at h
  simpa only [Fin.partialProd, Fin.val_last, List.take_of_length_le (le_of_eq List.length_ofFn)]
    using h.symm

/-- Keep the surrounding factors fixed and multiply the two adjacent values at i. -/
theorem productAt_merge {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (i : Fin n)
    (b : Fin (n + 1) → A) (c : Fin n → A)
    (h : ∀ j, j ≠ i → b (i.succ.succAbove j) = c j) :
    (List.ofFn b).prod = productAt c i (b i.castSucc * b i.succ) := by
  rw [prod_merge i, productAt_apply]
  apply congrArg (fun f : Fin n → A => (List.ofFn f).prod)
  funext j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self, Fin.contractNth_apply_of_eq _ _ _ _ rfl]
  rw [Function.update_of_ne hj, ← h j hj]
  rcases lt_or_gt_of_ne hj with hl | hr
  · rw [Fin.succAbove_succ_of_le _ _ hl.le, Fin.contractNth_apply_of_lt _ _ _ _ hl]
  · rw [Fin.succAbove_succ_of_lt _ _ hr, Fin.contractNth_apply_of_gt _ _ _ _ hr]

end GlobalResolutions.Kernel
