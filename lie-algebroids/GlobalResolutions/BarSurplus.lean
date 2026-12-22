module

public import GlobalResolutions.BarHomogeneous

@[expose] public section

/-!
# Surplus degree before a bar operation

A nonzero differential or merger has the required total form degree
on the original word. In positive dimension at most one original
zero-form can participate. The two zero-form operands of a merger
can both survive only at a vertex.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar

variable {k p b : ℕ}

namespace Position

variable (z : Position k b) (α : Fin (blocks z.1).length → Fin (p + 1))
    (a : Fin (p + 1))

private theorem original_split (z : Position k b)
    (α : Fin (blocks z.1).length → Fin (p + 1)) (a : Fin (p + 1)) :
    List.ofFn α = (List.ofFn α).take z.2.val ++
      (List.ofFn (z.assignments _ (α, a)).2 ++ (List.ofFn α).drop (z.2.val + (b + 1))) := by
  rw [z.assignments_operands, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

theorem assignment_sum :
    (∑ i, ((z.assignments _ (α, a)).1 i).val) + (∑ i, ((z.assignments _ (α, a)).2 i).val) =
      (∑ i, (α i).val) + a.val := by
  have s {n : ℕ} (v : Fin n → Fin (p + 1)) :
      ∑ i, (v i).val = ((List.ofFn v).map Fin.val).sum := by
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  rw [s, s, s, z.assignments_result]
  conv_rhs => rw [z.original_split α a]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

theorem count_zero (h : ∀ i, (z.assignments _ (α, a)).1 i ≠ 0) :
    (List.ofFn α).count 0 = (List.ofFn (z.assignments _ (α, a)).2).count 0 := by
  have hz : (List.ofFn (z.assignments _ (α, a)).1).count 0 = 0 := by
    rwa [List.count_eq_zero, List.mem_ofFn, not_exists]
  rw [z.assignments_result, List.count_append, List.count_cons] at hz
  conv_lhs => rw [z.original_split α a]
  rw [List.count_append, List.count_append]
  omega

end Position

namespace Operation

variable (o : Operation)

private theorem count_operand_zero (s : o.Parts p) (h : 0 < o.formDegree s) :
    (List.ofFn s).count 0 ≤ 1 := by
  cases o with
  | unary =>
    exact List.count_le_length.trans_eq List.length_ofFn
  | binary =>
    rw [binary_formDegree] at h
    have he : List.ofFn s = [s 0, s 1] := rfl
    simp only [he, List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> simp_all

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Input k → Forms E A p) (u : Original p k o.removed) {x : E}

/-- A single degree choice contributes only in the indicated dimension.
The equality uses natural numbers without truncated subtraction. -/
theorem originalPart_support (a : Fin (p + 1)) (h : o.originalPart m f u a x ≠ 0) :
    (∑ i, (u.2 i).val) + 2 = (blocks u.1.1).length + p ∧
      (p = 0 → (blocks u.1.1).length = o.removed + 1) ∧
      (0 < p → (List.ofFn u.2).count 0 ≤ 1) := by
  let r := u.1.assignments (Fin (p + 1)) (u.2, a)
  have ha : o.formDegree r.2 = a.val := by
    by_contra hn
    exact h (congrFun (o.originalPart_off m f u a hn) x)
  have he := expanded_support (o.newDegrees m u.1.change)
    (o.pieceInputs m f u.1.change r.2) ⟨u.1.result, r.1⟩ (x := x) (by
      intro hz
      exact h ((congrArg ((-1 : ℝ) ^ o.sign m u.1.change • ·) hz).trans (smul_zero _)))
  dsimp only at he
  have hl := u.1.length_result
  refine ⟨?_, fun hp => ?_, fun hp => ?_⟩
  · have hs := u.1.assignment_sum u.2 a
    have hb : o.removed ≤ 1 := by cases o <;> decide
    unfold formDegree at ha
    dsimp [r] at ha he
    omega
  · have := he.2.1 hp
    omega
  · have hn := he.2.2 hp
    have hn' := hn u.1.newSlot
    rw [show r.1 u.1.newSlot = a from u.1.assignments_at u.2 a] at hn'
    rw [u.1.count_zero u.2 a hn]
    exact o.count_operand_zero r.2 (ha.symm ▸ Fin.pos_of_ne_zero hn')

theorem original_support (h : o.original m f u x ≠ 0) :
    (∑ i, (u.2 i).val) + 2 = (blocks u.1.1).length + p ∧
      (p = 0 → (blocks u.1.1).length = o.removed + 1) ∧
      (0 < p → (List.ofFn u.2).count 0 ≤ 1) := by
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact o.originalPart_support m f u a ha

end Operation

end GlobalResolutions.Kernel.Bar
