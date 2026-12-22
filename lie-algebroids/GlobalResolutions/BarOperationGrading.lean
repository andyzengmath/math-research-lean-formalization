module

public import GlobalResolutions.BarOperation
public import GlobalResolutions.BarDifferentialGrading

@[expose] public section

/-!
# Object displacements in a changed word

One new distinguished input replaces the changed fragment. It crosses
as many original objects as there were morphisms in the fragment.
All other distinguished inputs still cross one object each.
-/

open GlobalResolutions.Kernel.Twist
open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar

variable {k b l p : ℕ}

namespace Change

variable (c : Change k b)

/-- The replacement crosses zero, one or two objects for a unary or binary operation. -/
def steps (i : Fin c.arity) : ℤ :=
  if i = c.2 then c.1.flags.count true else 1

theorem sum_steps : (∑ i, c.steps i) = k := by
  have h (i : Fin c.arity) : c.steps i =
      1 + if i = c.2 then (c.1.flags.count true : ℤ) - 1 else 0 := by
    unfold steps
    split <;> omega
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, arity]
  have := c.1.total
  omega

/-- Each true flag contributes one to the displacement of the replacement. -/
theorem sum_operand_steps :
    (∑ i, Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1) (c.operand i)) =
      (c.1.flags.count true : ℤ) := by
  have h (i : Fin (b + 1)) :
      Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1) (c.operand i) =
        if c.1.val i then 1 else 0 := by
    have he : (address (c.operand i)).1 = c.1.val i :=
      congrArg Prod.fst (c.1.operand_address c.2 i)
    rw [← he]
    cases c.operand i <;> rfl
  simp_rw [h]
  rw [Finset.sum_boole, Pattern.flags, List.count_ofFn]

theorem steps_replace :
    (Sum.elim (fun _ => (0 : ℤ)) c.steps : Input c.arity → ℤ) =
      c.replace (Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1)) (c.1.flags.count true) := by
  funext i
  cases i with
  | inl => rfl
  | inr a =>
    by_cases ha : a = c.2 <;> simp [steps, replace, Pattern.replace, origin, ha]

end Change

namespace Operation

variable {E n : Type*} [Fintype n] {obj : n → Fin (l + 1)} {grade : n → ℤ} {x : E}
    (o : Operation) (m : Fin k → ℤ) (f : Input k → Forms E (Matrix n n ℝ) p)
    (hf : ∀ i, HasShift obj grade (Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1) i)
      (inputDegree m i) (f i) x)

include hf

private theorem shift_replace (c : Change k b) (d : ℤ) (v : Forms E (Matrix n n ℝ) p)
    (hv : HasShift obj grade (c.1.flags.count true) d v x) (i : Input c.arity) :
    HasShift obj grade (Sum.elim (fun _ => (0 : ℤ)) c.steps i)
      (inputDegree (c.degrees m d) i) (c.replace f v i) x := by
  rw [c.steps_replace, Change.degrees, Pattern.degree_replace]
  unfold Change.replace Pattern.replace
  cases origin c.1.total c.2 i with
  | none => exact hv
  | some j => exact hf j

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq n] {P : Set E}
    (hs : ∀ i, SmoothForms P (f i)) (hx : x ∈ P)

include hs hx

theorem shift_inputs (c : Change k o.removed) (i : Input c.arity) :
    HasShift obj grade (Sum.elim (fun _ => (0 : ℤ)) c.steps i)
      (inputDegree (o.newDegrees m c) i) (o.inputs m f c i) x := by
  apply shift_replace m f hf
  rw [← c.sum_operand_steps]
  cases o with
  | unary =>
    erw [Fin.sum_univ_one]
    exact (hf _).differential (hs _) hx
  | binary =>
    erw [Fin.sum_univ_two]
    exact (hf _).product (hf _)

theorem shift_pieceInputs (c : Change k o.removed) (s : o.Parts p) (i : Input c.arity) :
    HasShift obj grade (Sum.elim (fun _ => (0 : ℤ)) c.steps i)
      (inputDegree (o.newDegrees m c) i) (o.pieceInputs m f c s i) x := by
  apply shift_replace m f hf
  rw [← c.sum_operand_steps]
  cases o with
  | unary =>
    erw [Fin.sum_univ_one]
    exact (hf _).differentialPiece (hs _) hx _
  | binary =>
    erw [Fin.sum_univ_two]
    exact (hf _).productPiece (hf _) _

end Operation

end GlobalResolutions.Kernel.Bar
