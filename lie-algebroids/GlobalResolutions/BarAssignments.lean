module

public import GlobalResolutions.BarChange

@[expose] public section

/-!
# Transporting homogeneous assignments through a bar operation

Replacing a block keeps every degree in the prefix and suffix. The new
slot has its own degree, while the removed degrees stay in their original
order as the arguments of the operation. Both lists recover the original
choice, even if many entries have equal values.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar.Position

variable {k b : ℕ} (z : Position k b) {D : Type*}

/-- Position of the distinguished letter in the new word. -/
def newSlot : Fin (blocks z.result).length :=
  ⟨z.2.val, by have := z.length_result; omega⟩

@[simp] theorem newSlot_val : z.newSlot.val = z.2.val := rfl

private theorem ofFn_get_cast {n : ℕ} (l : List D) (h : n = l.length) :
    List.ofFn (l.get ∘ Fin.cast h) = l := by
  subst n
  exact List.ofFn_get _

private theorem drop_ofFn {n : ℕ} (v : Fin n → D) (i : Fin n) :
    (List.ofFn v).drop i.val = v i :: (List.ofFn v).drop (i.val + 1) := by
  rw [List.drop_eq_getElem_cons (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]

private theorem after_prefix {n : ℕ} {v : Fin n → D} (i : Fin n)
    {l r : List D} {a : D} (h : List.ofFn v = l ++ a :: r) (hl : l.length = i.val) :
    v i = a := by
  have he := drop_ofFn v i
  rw [h, List.drop_left' hl] at he
  exact (List.cons.inj he).1.symm

/-- The new slot is the marked morphism, with the suffix rank of this change. -/
theorem input_newSlot : input z.result z.newSlot = .inr z.change.2 := by
  have h := z.replace_list (fun _ => false) true
  rw [labels, List.map_ofFn] at h
  have he := after_prefix z.newSlot h (by
    rw [List.length_map, List.length_take, labels_length, newSlot_val, min_eq_left (by omega)])
  rw [Function.comp_apply] at he
  cases hj : input z.result z.newSlot with
  | inl i => simp [hj, Change.replace, Pattern.replace, origin] at he
  | inr i =>
    by_cases hi : i = z.change.2
    · rw [hi]
    · simp [hj, hi, Change.replace, Pattern.replace, origin] at he

/-- Exchange the old operand degrees for a single new degree, keeping
the old degrees as the second output. The inverse inserts them back. -/
def assignments (D : Type*) :
    ((Fin (blocks z.1).length → D) × D) ≃
      ((Fin (blocks z.result).length → D) × (Fin (b + 1) → D)) where
  toFun x :=
    (((List.ofFn x.1).take z.2.val ++ x.2 ::
      (List.ofFn x.1).drop (z.2.val + (b + 1))).get ∘ Fin.cast (by
        have := z.length_result
        simp only [List.length_append, List.length_take, List.length_cons, List.length_drop,
          List.length_ofFn]
        omega),
     (((List.ofFn x.1).drop z.2.val).take (b + 1)).get ∘ Fin.cast (by
       rw [List.length_take, List.length_drop, List.length_ofFn, min_eq_left (by omega)]))
  invFun y :=
    (((List.ofFn y.1).take z.2.val ++
      (List.ofFn y.2 ++ (List.ofFn y.1).drop (z.2.val + 1))).get ∘ Fin.cast (by
        have := z.length_result
        simp only [List.length_append, List.length_take, List.length_drop, List.length_ofFn]
        omega),
     y.1 z.newSlot)
  left_inv := by
    rintro ⟨α, a⟩
    have hp : ((List.ofFn α).take z.2.val).length = z.2.val := by
      rw [List.length_take, List.length_ofFn, min_eq_left (by omega)]
    apply Prod.ext
    · apply List.ofFn_injective
      simp only [ofFn_get_cast]
      rw [List.take_left' hp, ← List.drop_drop (i := 1), List.drop_left' hp,
        List.drop_succ_cons, List.drop_zero, ← List.drop_drop, List.take_append_drop,
        List.take_append_drop]
    · dsimp only
      refine after_prefix z.newSlot (r := (List.ofFn α).drop (z.2.val + (b + 1))) ?_ hp
      simp only [ofFn_get_cast]
  right_inv := by
    rintro ⟨β, γ⟩
    have hp : ((List.ofFn β).take z.2.val).length = z.2.val := by
      have := z.length_result
      rw [List.length_take, List.length_ofFn, min_eq_left (by omega)]
    apply Prod.ext <;> apply List.ofFn_injective <;> simp only [ofFn_get_cast]
    · have hβ := drop_ofFn β z.newSlot
      rw [newSlot_val] at hβ
      rw [List.take_left' hp, ← List.drop_drop (i := b + 1), List.drop_left' hp,
        List.drop_left' List.length_ofFn, ← hβ, List.take_append_drop]
    · rw [List.drop_left' hp, List.take_left' List.length_ofFn]

variable (α : Fin (blocks z.1).length → D) (a : D)

theorem assignments_result :
    List.ofFn (z.assignments D (α, a)).1 =
      (List.ofFn α).take z.2.val ++ a :: (List.ofFn α).drop (z.2.val + (b + 1)) := by
  simp only [assignments, Equiv.coe_fn_mk, ofFn_get_cast]

theorem assignments_operands :
    List.ofFn (z.assignments D (α, a)).2 =
      ((List.ofFn α).drop z.2.val).take (b + 1) := by
  simp only [assignments, Equiv.coe_fn_mk, ofFn_get_cast]

@[simp] theorem assignments_at : (z.assignments D (α, a)).1 z.newSlot = a := by
  apply after_prefix z.newSlot (z.assignments_result α a)
  rw [List.length_take, List.length_ofFn, newSlot_val, min_eq_left (by omega)]

end GlobalResolutions.Kernel.Bar.Position
