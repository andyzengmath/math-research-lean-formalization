module

public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-!
# One index type for a finite list of graded frames

Each side has an occurrence label and the same grading function.
All dimensions can vary with the occurrence and the degree.
-/

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

variable {k : ℕ} {G : Type*}

/-- A separate free and coordinate summand for each object occurrence. -/
abbrev GradedIndex (n d : Fin (k + 1) → G → ℕ) :=
  (Σ j, Σ g, Fin (n j g)) ⊕ (Σ j, Σ g, Fin (d j g))

namespace GradedIndex

def freeLabel (j : Fin (k + 1)) : Fin (k + 1 + k + 1) :=
  j.castAdd (k + 1)

def frameLabel (j : Fin (k + 1)) : Fin (k + 1 + k + 1) :=
  Fin.natAdd (k + 1) j

variable (n d : Fin (k + 1) → G → ℕ)

def free (j : Fin (k + 1)) : (Σ g, Fin (n j g)) ↪ GradedIndex n d :=
  ⟨fun v => Sum.inl ⟨j, v⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2⟩

def frame (j : Fin (k + 1)) : (Σ g, Fin (d j g)) ↪ GradedIndex n d :=
  ⟨fun v => Sum.inr ⟨j, v⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2⟩

def obj : GradedIndex n d → Fin (k + 1 + k + 1)
  | .inl u => freeLabel u.1
  | .inr u => frameLabel u.1

def grade (δ : G → ℤ) : GradedIndex n d → ℤ
  | .inl u => δ u.2.1
  | .inr u => δ u.2.1

theorem labels_ne (j i : Fin (k + 1)) : freeLabel j ≠ frameLabel i := by
  intro h
  have he : j.val = k + 1 + i.val := congrArg Fin.val h
  omega

theorem obj_free_iff (j : Fin (k + 1)) (r : GradedIndex n d) :
    obj n d r = freeLabel j ↔ r ∈ Set.range (free n d j) := by
  constructor
  · intro he
    rcases r with ⟨i, v⟩ | ⟨i, v⟩
    · have hij : i = j := Fin.castAdd_injective _ (k + 1) he
      subst i
      exact ⟨v, rfl⟩
    · exact (labels_ne j i he.symm).elim
  · rintro ⟨v, rfl⟩
    rfl

theorem obj_frame_iff (j : Fin (k + 1)) (r : GradedIndex n d) :
    obj n d r = frameLabel j ↔ r ∈ Set.range (frame n d j) := by
  constructor
  · intro he
    rcases r with ⟨i, v⟩ | ⟨i, v⟩
    · exact (labels_ne i j he).elim
    · have hj : k + 1 + i.val = k + 1 + j.val := congrArg Fin.val he
      have hij : i = j := Fin.ext (Nat.add_left_cancel hj)
      subst i
      exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    rfl

end GradedIndex

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
