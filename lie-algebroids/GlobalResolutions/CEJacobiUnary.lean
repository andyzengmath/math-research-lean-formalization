module

public import GlobalResolutions.CEJacobiator

@[expose] public section

/-!
# The unary term of the Jacobiator
-/

open scoped DirectSum

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)]
variable (l : List (⨁ i, G i) → ⨁ i, G i)

/-- There is no positive inner arity in the empty word. -/
theorem jacobiator_zero (w : Fin 0 → Σ i, G i) : jacobiator G l w = 0 := by
  simp [jacobiator, Finset.sum_filter]

/-- The only positive cut in arity one puts the input in the inner bracket. -/
theorem jacobiator_one (w : Fin 1 → Σ i, G i) :
    jacobiator G l w = l [l [DirectSum.of G (w 0).1 (w 0).2]] := by
  rw [jacobiator, Finset.sum_filter, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    ite_eq_right (Nat.lt_irrefl 0), zero_add, ite_eq_left Nat.zero_lt_one,
    Finset.sum_filter, Fintype.sum_unique,
    show (default : Equiv.Perm (Fin 1)) = 1 from rfl]
  simp [IsUnshuffle, List.ofFn_succ, jacobiTerm, inversionWeight, slotInputs]

variable [∀ i, Module ℝ (G i)]

/-- The arity-one identity tests the square of the differential on each summand. -/
theorem jacobiator_eq_zero_iff (d : Module.End ℝ (⨁ i, G i)) (hu : ∀ x, l [x] = -d x) :
    (∀ (n : ℕ) (w : Fin n → Σ i, G i), jacobiator G l w = 0) ↔
      d ^ 2 = 0 ∧ JacobiIdentities G l := by
  have unary (w : Fin 1 → Σ i, G i) :
      jacobiator G l w = (d ^ 2) (DirectSum.of G (w 0).1 (w 0).2) := by
    rw [jacobiator_one, hu, hu, map_neg, neg_neg, pow_two, mul_apply_eq_comp]
  constructor
  · intro h
    refine ⟨DirectSum.linearMap_ext ℝ fun i => LinearMap.ext fun x => ?_, fun n _ => h n⟩
    have hw := h 1 (fun _ => ⟨i, x⟩)
    rw [unary] at hw
    exact hw
  · rintro ⟨h, hj⟩ (_ | _ | n) w
    · exact jacobiator_zero G l w
    · rw [unary, h, LinearMap.zero_apply]
    · exact hj _ (by omega) w

end GlobalResolutions.Kernel.CE
