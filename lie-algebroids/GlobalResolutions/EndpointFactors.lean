module

public import GlobalResolutions.EndpointAssignment
public import GlobalResolutions.CollisionFactors
public import GlobalResolutions.IgusaTop

@[expose] public section

/-!
# Removing the first or last zero-form from a jet product

Deleting an empty argument row preserves every other factor.
The deleted factor multiplies the remaining product on its original side.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint

variable {n m d : ℕ} {E A V : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {q : Fin (n + 1) → ℕ}
    (f : ∀ i, Coefficient E A d (q i)) (x : E) (v : Fin n ⊕ Fin (m + 1) → V)
    (t : Fin (n + 1) → TangentJet V d)

theorem retained_factors (i : Fin (n + 1)) (hi : q i = 0) (e : Assignment q m) :
    (fun j => jetFactors f x (v ∘ faceAxis n m) t e (i.succAbove j)) =
      jetFactors (q := fun j => q (i.succAbove j)) (fun j => f (i.succAbove j))
        x v (t ∘ i.succAbove) (delete m i hi e) := rfl

theorem empty_factor (i : Fin (n + 1)) (hi : q i = 0) (e : Assignment q m) :
    jetFactors f x (v ∘ faceAxis n m) t e i = f i (x, (t i).1) 0 := by
  refine congrArg (f i (x, (t i).1)) ?_
  funext a
  exact Fin.elim0 (Fin.cast hi a)

/-- A first function acts by left multiplication. -/
theorem jetTop_first (r : ℕ) (h : q 0 = 0) :
    jetTop f r x (v ∘ faceAxis n m) t = f 0 (x, (t 0).1) 0 *
      jetTop (q := fun j : Fin n => q j.succ) (fun j => f j.succ) r x v (t ∘ Fin.succ) := by
  rw [← Fin.succAbove_zero (n := n)]
  unfold jetTop
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (delete m 0 h) _ _ fun e => ?_
  rw [delete_weight, mul_smul_comm]
  congr 1
  change (List.ofFn (jetFactors f x (v ∘ faceAxis n m) t e)).prod = _ *
    (List.ofFn (jetFactors _ x v _ (delete m 0 h e))).prod
  rw [← retained_factors, Fin.succAbove_zero, List.ofFn_succ, List.prod_cons,
    empty_factor f x v t 0 h]

/-- A last function acts by right multiplication. -/
theorem jetTop_last (r : ℕ) (h : q (Fin.last n) = 0) :
    jetTop f r x (v ∘ faceAxis n m) t =
      jetTop (q := fun j : Fin n => q j.castSucc) (fun j => f j.castSucc) r x v
        (t ∘ Fin.castSucc) * f (Fin.last n) (x, (t (Fin.last n)).1) 0 := by
  rw [← Fin.succAbove_last (n := n)]
  unfold jetTop
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv (delete m (Fin.last n) h) _ _ fun e => ?_
  rw [delete_weight, smul_mul_assoc]
  congr 1
  change (List.ofFn (jetFactors f x (v ∘ faceAxis n m) t e)).prod =
    (List.ofFn (jetFactors _ x v _ (delete m (Fin.last n) h e))).prod * _
  rw [← retained_factors, Fin.succAbove_last, List.ofFn_succ_last, List.prod_append,
    List.prod_singleton, empty_factor f x v t (Fin.last n) h]

end GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint
