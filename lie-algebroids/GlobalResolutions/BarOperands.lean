module

public import GlobalResolutions.BarOrigin
public import GlobalResolutions.BarPositions

@[expose] public section

/-!
# The original inputs of a bar operation

Keep the actual labels of the one or two operands and identify every
unchanged label after shrinking the subword to one distinguished letter.
This works for zero structure counts on either side.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {k b : ℕ}

def inputDegree (m : Fin k → ℤ) : Input k → ℤ := Sum.elim (fun _ => 1) m

namespace Pattern

variable (t : Pattern k b) (a : Fin (t.remaining + 1))

/-- The i-th old letter in the fragment. Shift its local rank by the
number of morphisms to the right of the whole fragment. -/
def operand (i : Fin (b + 1)) : Input k :=
  let j := Fin.cast t.length_flags.symm i
  if h : isMap t.flags j then
    .inr ⟨Twist.rank t.flags j + a.val, by
      have h₁ := rank_lt t.flags j h
      have h₂ := t.total
      omega⟩
  else
    .inl ⟨Twist.rank t.flags j + a.val, by
      have h₁ := rank_le t.flags j
      have h₂ := t.total
      omega⟩

theorem operand_address (i : Fin (b + 1)) :
    address (t.operand a i) = (t.val i, (t.flags.drop (i.val + 1)).count true + a.val) := by
  have h : isMap t.flags (Fin.cast t.length_flags.symm i) = t.val i := by
    exact List.get_ofFn t.val (Fin.cast t.length_flags.symm i)
  unfold operand
  dsimp only
  split <;> rename_i h' <;> rw [address, ← h]
  · rw [h']
    rfl
  · rw [Bool.eq_false_iff.mpr h']
    rfl

theorem operand_labels :
    (List.ofFn (t.operand a)).map address = addresses a.val t.flags := by
  rw [List.map_ofFn, List.ofFn_congr t.length_flags.symm, ← addresses_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [Function.comp_apply, operand_address]
  exact Prod.ext (List.get_ofFn t.val i).symm rfl

variable (u : Occurrence k t.flags)

/-- Applying the operation to the labels in the new indexing reads
exactly the sublist at its original position. -/
theorem original_operands :
    List.ofFn (t.operand (t.mark u).1) =
      ((labels u.counts).drop u.start).take (b + 1) := by
  apply List.map_injective_iff.mpr address_injective
  rw [operand_labels]
  have he := u.middle_labels
  rw [t.length_flags] at he
  exact he.symm

theorem remaining_labels :
    (labels (t.mark u).2).map (origin t.total (t.mark u).1) =
      ((labels u.counts).take u.start).map some ++ none ::
        ((labels u.counts).drop (u.start + (b + 1))).map some := by
  have he := u.replacement_labels t.total
  rw [t.length_flags] at he
  exact he

theorem new_length :
    (blocks (t.mark u).2).length + b = (blocks u.counts).length := by
  have h := congrArg List.length u.split
  rw [List.length_append, List.length_append, t.length_flags] at h
  change (blocks (u.sides t.total).marked).length + _ = _
  rw [Sides.length_marked]
  simp only [Occurrence.sides]
  omega

variable {V : Type*}

/-- Replace the subword while keeping every surrounding input in its original order. -/
def replace (f : Input k → V) (value : V) (i : Input (t.remaining + 1)) : V :=
  (origin t.total a i).elim value f

theorem replace_at (f : Input k → V) (value : V) :
    t.replace a f value (.inr a) = value := by simp [replace, origin]

theorem replace_ne (f : Input k → V) (v w : V) (i : Input (t.remaining + 1)) (hi : i ≠ .inr a) :
    t.replace a f v i = t.replace a f w i := by
  cases i with
  | inl => rfl
  | inr j =>
    have h : j ≠ a := by simpa using hi
    simp [replace, origin, h]

/-- Total degrees after a replacement of degree m'. -/
def degrees (m : Fin k → ℤ) (m' : ℤ) (i : Fin (t.remaining + 1)) : ℤ :=
  t.replace a (inputDegree m) m' (.inr i)

theorem degree_replace (m : Fin k → ℤ) (m' : ℤ) :
    inputDegree (t.degrees a m m') = t.replace a (inputDegree m) m' := by
  funext i
  cases i <;> rfl

theorem replace_list (f : Input k → V) (value : V) :
    (labels (t.mark u).2).map (t.replace (t.mark u).1 f value) =
      ((labels u.counts).take u.start).map f ++ value ::
        ((labels u.counts).drop (u.start + (b + 1))).map f := by
  have he := congrArg (List.map (fun i : Option (Input k) => i.elim value f))
    (t.remaining_labels u)
  rw [List.map_map, List.map_append, List.map_map, List.map_cons, List.map_map] at he
  exact he

end Pattern

end GlobalResolutions.Kernel.Bar
