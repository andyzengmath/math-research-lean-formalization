module

public import GlobalResolutions.CEBracketInputs
public import GlobalResolutions.CEDecalage

@[expose] public section

/-!
# Moving the suspensions past mixed inputs
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

/-- An argument has to cross the suspensions of the next k arguments. -/
def slotSign (k : ℕ) : Module.End ℝ (⨁ i, G i) :=
  DirectSum.toModule ℝ ℕ _ fun i => koszul ((k : ℤ) * i) • DirectSum.lof ℝ ℕ G i

theorem slotSign_of (k i : ℕ) (x : G i) :
    slotSign G k (DirectSum.of G i x) = koszul ((k : ℤ) * i) • DirectSum.of G i x := by
  rw [slotSign, ← DirectSum.lof_eq_of ℝ, DirectSum.toModule_lof, LinearMap.smul_apply]

theorem slotSign_involutive (k : ℕ) : Function.Involutive (slotSign G k) := by
  intro v
  induction v using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of i x => rw [slotSign_of, map_zsmul, slotSign_of, ← mul_smul, koszul_sq, one_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Allows negative d, when the support condition forces v to be zero. -/
theorem slotSign_of_support (k : ℕ) (d : ℤ) (v : ⨁ i, G i)
    (h : ∀ i : ℕ, (i : ℤ) ≠ d → v i = 0) :
    slotSign G k v = koszul (k * d) • v := by
  apply DirectSum.ext
  intro i
  have hs : slotSign G k v i = koszul ((k : ℤ) * i) • v i := by
    clear h
    induction v using DirectSum.induction_on with
    | zero => rw [map_zero, DirectSum.zero_apply, smul_zero]
    | of j x =>
      rw [slotSign_of, DirectSum.smul_apply]
      by_cases e : i = j
      · rw [e]
      · rw [DirectSum.of_eq_of_ne _ _ _ e, smul_zero, smul_zero]
    | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, smul_add]
  rw [hs, DirectSum.smul_apply]
  by_cases hi : (i : ℤ) = d
  · rw [hi]
  · rw [h i hi, smul_zero, smul_zero]

/-- Apply the décalage sign in each position. Parameter r counts the
additional arguments following this block. -/
noncomputable def decalageInputs (r : ℕ) : List (⨁ i, G i) → List (⨁ i, G i)
  | [] => []
  | x :: w => slotSign G (w.length + r) x :: decalageInputs r w

theorem length_decalageInputs (r : ℕ) (w : List (⨁ i, G i)) :
    (decalageInputs G r w).length = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [decalageInputs, List.length_cons, ih, List.length_cons]

theorem decalageInputs_append (r : ℕ) (v w : List (⨁ i, G i)) :
    decalageInputs G r (v ++ w) =
      decalageInputs G (w.length + r) v ++ decalageInputs G r w := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    rw [List.cons_append, decalageInputs, List.length_append, add_assoc, ih,
      decalageInputs, List.cons_append]

theorem decalageInputs_involutive (r : ℕ) : Function.Involutive (decalageInputs G r) := by
  intro w
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [decalageInputs, decalageInputs, length_decalageInputs, slotSign_involutive G _ x, ih]

end GlobalResolutions.Kernel.CE
