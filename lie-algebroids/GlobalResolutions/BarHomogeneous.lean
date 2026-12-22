module

public import GlobalResolutions.BarOriginalInputs
public import GlobalResolutions.BarVanishing

@[expose] public section

/-!
# Form degree at an operated slot

Differentiation raises the degree by one. A product adds the two input
degrees. Thus the auxiliary finite sum over the degree of the new slot
has at most one nonzero term and is empty above the dimension.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

namespace Operation

variable (o : Operation) {p k : ℕ}

/-- Degree of the output form before truncation to the simplex dimension. -/
def formDegree (s : o.Parts p) : ℕ :=
  (∑ i, (s i).val) + (1 - o.removed)

@[simp] theorem unary_formDegree (s : unary.Parts p) :
    unary.formDegree s = (s 0).val + 1 := by
  change (∑ i : Fin 1, (s i).val) + 1 = _
  rw [Fintype.sum_unique]
  rfl

@[simp] theorem binary_formDegree (s : binary.Parts p) :
    binary.formDegree s = (s 0).val + (s 1).val := by
  change (∑ i : Fin 2, (s i).val) = _
  rw [Fin.sum_univ_two]
  rfl

def operandDegrees (u : Original p k o.removed) : o.Parts p :=
  (u.1.assignments (Fin (p + 1)) (u.2, 0)).2

theorem operandDegrees_eq (u : Original p k o.removed) (a : Fin (p + 1)) :
    o.operandDegrees u = (u.1.assignments (Fin (p + 1)) (u.2, a)).2 := rfl

theorem operandDegrees_list (u : Original p k o.removed) :
    List.ofFn (o.operandDegrees u) =
      ((List.ofFn u.2).drop u.1.2.val).take (o.removed + 1) :=
  u.1.assignments_operands u.2 0

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Input k → Forms E A p)

theorem piece_off (c : Change k o.removed) (s : o.Parts p)
    (a : Fin (p + 1)) (h : o.formDegree s ≠ a.val) : o.piece m f c s a = 0 := by
  cases o with
  | unary =>
    rw [unary_formDegree] at h
    exact differentialPiece_off _ _ _ h
  | binary =>
    rw [binary_formDegree] at h
    exact productPiece_off _ _ _ _ _ h

theorem originalPart_off (u : Original p k o.removed)
    (a : Fin (p + 1)) (h : o.formDegree (o.operandDegrees u) ≠ a.val) :
    o.originalPart m f u a = 0 := by
  let r := (u.1.assignments (Fin (p + 1)) (u.2, a)).1
  let z : ExpansionIndex p u.1.change.arity := ⟨u.1.result, r⟩
  have he : o.pieceInputs m f u.1.change (o.operandDegrees u)
      (input u.1.result u.1.newSlot) (r u.1.newSlot) = 0 := by
    rw [u.1.input_newSlot, pieceInputs, Change.replace, Pattern.replace_at,
      show r u.1.newSlot = a from u.1.assignments_at u.2 a]
    exact o.piece_off m f _ _ _ h
  have hz := expanded_zero_of_coefficient (o.newDegrees m u.1.change) _ z u.1.newSlot he
  funext x
  exact (congrArg ((-1 : ℝ) ^ o.sign m u.1.change • ·) (congrFun hz x)).trans (smul_zero _)

theorem original_at (u : Original p k o.removed)
    (a : Fin (p + 1)) (h : o.formDegree (o.operandDegrees u) = a.val) :
    o.original m f u = o.originalPart m f u a := by
  funext x
  exact Fintype.sum_eq_single a fun b hb =>
    congrFun (o.originalPart_off m f u b (fun e => hb (Fin.ext (e.symm.trans h)))) x

theorem original_above (u : Original p k o.removed)
    (h : p < o.formDegree (o.operandDegrees u)) : o.original m f u = 0 := by
  funext x
  exact Finset.sum_eq_zero fun a _ =>
    congrFun (o.originalPart_off m f u a (by omega)) x

end Operation

end GlobalResolutions.Kernel.Bar
