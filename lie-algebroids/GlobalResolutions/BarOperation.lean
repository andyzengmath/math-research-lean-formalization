module

public import GlobalResolutions.BarChange
public import GlobalResolutions.BarDifferentialPieces
public import GlobalResolutions.BarProduct

@[expose] public section

/-!
# The two local bar operations

The differential acts on one letter and the product on two consecutive
letters. Each replaces the original subword with a single morphism slot.
A structure-only change duplicates an object, and a pair of adjacent
morphisms omits the intermediate object.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

/-- The two nonzero local components of the bar differential. -/
inductive Operation where
  | unary
  | binary
  deriving DecidableEq

namespace Operation

/-- The length decreases by one for a merger. -/
def removed : Operation → ℕ
  | unary => 0
  | binary => 1

variable (o : Operation) {k b p : ℕ} (m : Fin k → ℤ)

/-- Degrees of the one or two original inputs, before taking a differential
or a product. No component is filtered out at this stage. -/
abbrev Parts (p : ℕ) := Fin (o.removed + 1) → Fin (p + 1)

/-- Total degree of the new slot. -/
def degree (c : Change k o.removed) : ℤ :=
  match o, c with
  | unary, t => inputDegree m (t.operand 0) + 1
  | binary, t => inputDegree m (t.operand 0) + inputDegree m (t.operand 1)

/-- On suspended inputs, b₁ is minus the differential and b₂ has the sign
of the total degree of the left input. -/
def localSign (c : Change k o.removed) : ℤ :=
  match o with
  | unary => 1
  | binary => inputDegree m (c.operand 0)

def newDegrees (c : Change k o.removed) : Fin c.arity → ℤ :=
  c.degrees m (o.degree m c)

/-- Exponent on the ordinary changed Taylor summand. -/
def sign (c : Change k o.removed) : ℤ :=
  bare m + c.before m + o.localSign m c + bare (o.newDegrees m c)

/-- The literal sign before the suspended kernel, at the original position. -/
def positionSign (z : Position k o.removed) : ℤ :=
  bare m + prefixDegree m z.1 z.2.val + o.localSign m z.change

theorem sign_eq (z : Position k o.removed) :
    o.positionSign m z + bare (o.newDegrees m z.change) = o.sign m z.change := by
  rw [positionSign, z.before_eq]
  rfl

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (f : Input k → Forms E A p)

/-- The actual relative form at the changed slot. -/
def value (c : Change k o.removed) : Forms E A p :=
  match o, c with
  | unary, t => differential (f (t.operand 0))
  | binary, t => product (inputDegree m (t.operand 0)) (f (t.operand 0)) (f (t.operand 1))

/-- Contribution from a prescribed component of every original operand. -/
def piece (c : Change k o.removed) (s : o.Parts p) : Forms E A p :=
  match o, c, s with
  | unary, t, r => differentialPiece (f (t.operand 0)) (r 0)
  | binary, t, r => productPiece (inputDegree m (t.operand 0)) (f (t.operand 0))
      (f (t.operand 1)) (r 0, r 1)

theorem value_eq_sum (c : Change k o.removed) :
    o.value m f c = ∑ s, o.piece m f c s := by
  cases o with
  | unary =>
    rw [value, differential_eq_sum]
    exact (Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin (p+1))) _).symm
  | binary =>
    rw [value, product_eq_sum]
    exact (Equiv.sum_comp (finTwoArrowEquiv (Fin (p+1))) _).symm

def inputs (c : Change k o.removed) : Input c.arity → Forms E A p :=
  c.replace f (o.value m f c)

def pieceInputs (c : Change k o.removed) (s : o.Parts p) : Input c.arity → Forms E A p :=
  c.replace f (o.piece m f c s)

theorem inputs_at (c : Change k o.removed) :
    o.inputs m f c (.inr c.2) = ∑ s, o.pieceInputs m f c s (.inr c.2) := by
  simp only [inputs, pieceInputs, Change.replace, Pattern.replace_at, value_eq_sum]

theorem inputs_off (c : Change k o.removed) (i : Input c.arity) (hi : i ≠ .inr c.2)
    (s : o.Parts p) : o.pieceInputs m f c s i = o.inputs m f c i :=
  c.1.replace_ne _ f _ _ i hi

theorem input_list (z : Position k o.removed) :
    (labels z.result).map (o.inputs m f z.change) =
      ((labels z.1).take z.2.val).map f ++ o.value m f z.change ::
      ((labels z.1).drop (z.2.val + (o.removed + 1))).map f := z.replace_list f _

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    (hf : ∀ i, SmoothForms P (f i))

include hf

private theorem smooth_replace (c : Change k b) (v : Forms E A p) (hv : SmoothForms P v)
    (i : Input c.arity) : SmoothForms P (c.replace f v i) := by
  unfold Change.replace Pattern.replace
  cases origin c.1.total c.2 i with
  | none => exact hv
  | some j => exact hf j

theorem smooth_inputs (c : Change k o.removed) (i : Input c.arity) :
    SmoothForms P (o.inputs m f c i) := by
  apply smooth_replace f hf
  cases o with
  | unary => exact (hf _).differential
  | binary => exact (hf _).product (hf _) _

theorem smooth_pieceInputs (c : Change k o.removed) (s : o.Parts p) (i : Input c.arity) :
    SmoothForms P (o.pieceInputs m f c s i) := by
  apply smooth_replace f hf
  cases o with
  | unary => exact (hf _).differentialPiece _
  | binary => exact (hf _).productPiece (hf _) _ _

end Operation

end GlobalResolutions.Kernel.Bar
