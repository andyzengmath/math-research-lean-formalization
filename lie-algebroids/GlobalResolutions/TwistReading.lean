module

public import GlobalResolutions.TwistMarking

@[expose] public section

/-!
# Reading back the slots of a marked word

For a candidate expansion, both the type of a slot and its degree are
visible in the code alone. Recovering the coefficient at an unmarked slot
also uses the supplied name of its degree-one structure form.
-/

open scoped Classical

noncomputable section

namespace GlobalResolutions.Kernel.Twist

variable {I : Type*} {special : I → Bool} {d k : ℕ}

/-- Unmarked letters use the degree-one component. -/
def component : I ⊕ Component I d → Component I d
  | .inl i => (i, 0)
  | .inr a => a

/-- A code together with its connection count. -/
abbrev Codes (I : Type*) (d k : ℕ) := Σ n, Code I d k n

/-- Read the distinguished slots and all form degrees. The filler at
unmarked slots never affects either of these lists. -/
def pattern (special : I → Bool) (filler : I) (c : Codes I d k) :
    List (Bool × Fin (d + 1)) :=
  List.ofFn fun i =>
    match c.2.letter (fun _ => filler) i with
    | .inl _ => (false, 0)
    | .inr a => (special a.1, a.2)

namespace MarkedWord

variable (w : MarkedWord I special d k)

def encode : Codes I d k := ⟨w.connections, w.code⟩

def connection (i : Fin (w.connections + w.code.higher + k)) : I :=
  (w.slot (Fin.cast w.length_eq i)).1

theorem letter_at (c : Fin (w.connections + w.code.higher + k) → I)
    (i : Fin w.length) :
    w.code.letter c (Fin.cast w.length_eq.symm i) =
      if i ∈ Set.range w.position then Sum.inr (w.slot i)
      else Sum.inl (c (Fin.cast w.length_eq.symm i)) := by
  split
  · rename_i h
    obtain ⟨a, rfl⟩ := h
    exact w.code.letter_mark c a
  · rename_i h
    refine w.code.letter_unmarked c ?_
    intro a ha
    exact h ⟨a, (finCongr w.length_eq.symm).injective ha⟩

/-- The codes remember the word order, including indistinguishable copies
of a form in different positions. -/
theorem pattern_encode (filler : I) :
    pattern special filler w.encode =
      List.ofFn (fun i => (special (w.slot i).1, (w.slot i).2)) := by
  unfold pattern encode
  refine (List.ofFn_congr w.length_eq _).trans ?_
  apply congrArg List.ofFn
  funext i
  dsimp only
  erw [w.letter_at (fun _ => filler) i]
  by_cases hi : i ∈ Set.range w.position
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi]
    obtain ⟨hs, hr⟩ := w.unmarked hi
    have he : (w.slot i).2 = 0 := Fin.ext hr
    simp only [hs, he]

/-- Every position recovers the original input and component, including
the degree-one structure slots between successive morphisms. -/
theorem component_letter (i : Fin w.length) :
    component (w.code.letter w.connection (Fin.cast w.length_eq.symm i)) =
      w.slot i := by
  rw [w.letter_at]
  split
  · rfl
  · rename_i hi
    have he : (w.slot i).2 = 0 := Fin.ext (w.unmarked hi).2
    apply Prod.ext
    · rfl
    · exact he.symm

theorem component_slots :
    component ∘ w.code.letter w.connection =
      fun i => w.slot (Fin.cast w.length_eq i) := by
  funext i
  exact w.component_letter (Fin.cast w.length_eq i)

end MarkedWord

end GlobalResolutions.Kernel.Twist
