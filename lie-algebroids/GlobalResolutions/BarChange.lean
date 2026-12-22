module

public import GlobalResolutions.BarOperands
public import GlobalResolutions.BarPrefix
public import GlobalResolutions.BarSuspension

@[expose] public section

/-!
# Reindexing the input side of the bar equation

For fixed arity the finitely many changes retain the type of each old
letter and the number of morphisms to their right. The remaining index
is an unrestricted tuple of insertion counts for the new word.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {k b : ℕ}

/-- The changing subword and the index of its replacement. -/
abbrev Change (k b : ℕ) := Σ t : Pattern k b, Fin (t.remaining + 1)

namespace Change

variable (c : Change k b)

abbrev arity := c.1.remaining + 1

def operand (i : Fin (b + 1)) : Input k := c.1.operand c.2 i

def replace {V : Type*} (f : Input k → V) (value : V) : Input c.arity → V :=
  c.1.replace c.2 f value

def degrees (m : Fin k → ℤ) (v : ℤ) : Fin c.arity → ℤ := c.1.degrees c.2 m v

/-- Sum of the suspended total degrees in the prefix. -/
def before (m : Fin k → ℤ) : ℤ :=
  beforeDegree m (c.1.flags.count true + c.2.val)

end Change

/-- Replacing at an actual position is a bijection, even when several
choices have equal coefficients in the algebra. -/
def changeEquiv (k b : ℕ) :
    Position k b ≃ Σ c : Change k b, Counts c.arity :=
  (positionEquiv k b).symm.trans <|
    (Equiv.sigmaCongrRight fun t : Pattern k b =>
      t.mark.trans (Equiv.sigmaEquivProd _ _).symm).trans
    (Equiv.sigmaAssoc (fun t : Pattern k b => fun _ : Fin (t.remaining + 1) =>
      Counts (t.remaining + 1))).symm

/-- At a tagged occurrence the bijection keeps the exact suffix rank. -/
theorem changeEquiv_apply (t : Pattern k b) (u : Occurrence k t.flags) :
    changeEquiv k b (t.position u) = ⟨⟨t,(t.mark u).1⟩,(t.mark u).2⟩ := by
  change changeEquiv k b (positionEquiv k b ⟨t,u⟩) = _
  rw [changeEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

namespace Position

variable (z : Position k b)

def change : Change k b := (changeEquiv k b z).1

def result : Counts z.change.arity := (changeEquiv k b z).2

theorem length_result : (blocks z.result).length + b = (blocks z.1).length := by
  obtain ⟨⟨t,u⟩, rfl⟩ := (positionEquiv k b).surjective z
  change (blocks (changeEquiv k b (t.position u)).2).length + b = _
  rw [changeEquiv_apply]
  exact t.new_length u

theorem operand_list :
    List.ofFn z.change.operand = ((labels z.1).drop z.2.val).take (b+1) := by
  obtain ⟨⟨t,u⟩, rfl⟩ := (positionEquiv k b).surjective z
  change List.ofFn (changeEquiv k b (t.position u)).1.operand = _
  rw [changeEquiv_apply]
  exact t.original_operands u

theorem replace_list {V : Type*} (f : Input k → V) (w : V) :
    (labels z.result).map (z.change.replace f w) =
      ((labels z.1).take z.2.val).map f ++ w ::
        ((labels z.1).drop (z.2.val + (b + 1))).map f := by
  obtain ⟨⟨t,u⟩, rfl⟩ := (positionEquiv k b).surjective z
  change (labels (changeEquiv k b (t.position u)).2).map
    ((changeEquiv k b (t.position u)).1.replace f w) = _
  rw [changeEquiv_apply]
  exact t.replace_list u f w

theorem replace_degrees (m : Fin k → ℤ) (v : ℤ) :
    (labels z.result).map (inputDegree (z.change.degrees m v)) =
      ((labels z.1).take z.2.val).map (inputDegree m) ++ v ::
        ((labels z.1).drop (z.2.val + (b+1))).map (inputDegree m) := by
  rw [Change.degrees, Pattern.degree_replace]
  exact z.replace_list (inputDegree m) v

theorem before_eq (m : Fin k → ℤ) :
    prefixDegree m z.1 z.2.val = z.change.before m := by
  obtain ⟨⟨t,u⟩, rfl⟩ := (positionEquiv k b).surjective z
  change prefixDegree m u.counts u.start = (changeEquiv k b (t.position u)).1.before m
  rw [changeEquiv_apply]
  exact prefixDegree_eq m u

/-- The remaining exponent is independent of the number of inserted
structure letters on either side, after extracting the new twist sign. -/
theorem sign_eq (m : Fin k → ℤ) (localSign degree : ℤ) :
    bare m + prefixDegree m z.1 z.2.val + localSign +
      inserted (z.change.degrees m degree) z.result =
    bare m + z.change.before m + localSign + bare (z.change.degrees m degree) +
      chi z.result (z.change.degrees m degree) := by
  rw [z.before_eq, inserted_eq, ← add_assoc]

end Position

end GlobalResolutions.Kernel.Bar
