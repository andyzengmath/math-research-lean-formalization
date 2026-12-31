module

public import GlobalResolutions.FunctionCharge

@[expose] public section

/-!
# Suspended degrees of an inserted word

Each letter records total degree first and ordinary form degree second.
Their difference is the internal degree of its coefficient. Moving each
coefficient past the later suspended forms gives the crossing exponent.
-/

namespace GlobalResolutions.Kernel.Bar.Inserted

open FunctionWord

/-- Suspended form degree. -/
def excess (l : List (ℤ × ℕ)) : ℤ := (ord l : ℤ) - l.length

/-- Suspended total degree. -/
def weight (l : List (ℤ × ℕ)) : ℤ := (l.map Prod.fst).sum - l.length

/-- Koszul exponent for collecting the suspended scalar forms. -/
def crossing : List (ℤ × ℕ) → ℤ
  | [] => 0
  | a :: l => (a.1 - (a.2 : ℤ)) * excess l + crossing l

theorem excess_append (l r : List (ℤ × ℕ)) : excess (l ++ r) = excess l + excess r := by
  simp [excess, ord]
  ring

theorem weight_append (l r : List (ℤ × ℕ)) : weight (l ++ r) = weight l + weight r := by
  simp [weight]
  ring

/-- The coefficients on the left cross every suspended form on the right. -/
theorem crossing_append (l r : List (ℤ × ℕ)) :
    crossing (l ++ r) = crossing l + crossing r + (weight l - excess l) * excess r := by
  induction l with
  | nil => simp [crossing, weight, excess, ord]
  | cons a l ih =>
    rw [List.cons_append, crossing, excess_append, ih, crossing]
    simp [weight, excess, ord]
    ring

end GlobalResolutions.Kernel.Bar.Inserted
