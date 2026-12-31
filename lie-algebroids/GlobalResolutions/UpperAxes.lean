module

public import GlobalResolutions.AssignedProduct
public import GlobalResolutions.UpperRescale

@[expose] public section

/-!
# Time-first directions in the two chart factors

The argument labels list both time blocks before the heights.
Only the time directions acquire a factor under rescaling.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Upper

open TimeShuffle (direction)

/-- Read each time or height direction in the product of the two source spaces. -/
def axes (l r a b : ℕ) :
    Fin (l + r) ⊕ Fin (a + b) → (Times l × Times a) × (Times r × Times b) :=
  Sum.elim
    (Fin.append (fun i : Fin l => (direction (.inl i), 0))
      (fun j : Fin r => (0, direction (.inl j))))
    (Fin.append (fun i : Fin a => (direction (.inr i), 0))
      (fun j : Fin b => (0, direction (.inr j))))

/-- The front times run at rate 1−c and the back times at rate c. -/
def rates (l r a b : ℕ) (c : ℝ) : Fin (l + r) ⊕ Fin (a + b) → ℝ :=
  Sum.elim (Fin.append (fun _ : Fin l => 1 - c) (fun _ : Fin r => c)) (fun _ => 1)

variable {l r a b : ℕ}

@[simp] theorem axes_front_time (i : Fin l) :
    axes l r a b (.inl (i.castAdd r)) = (direction (.inl i), 0) := by
  simp [axes]

@[simp] theorem axes_back_time (j : Fin r) :
    axes l r a b (.inl (j.natAdd l)) = (0, direction (.inl j)) := by
  simp [axes]

@[simp] theorem axes_front_height (i : Fin a) :
    axes l r a b (.inr (i.castAdd b)) = (direction (.inr i), 0) := by
  simp [axes]

@[simp] theorem axes_back_height (j : Fin b) :
    axes l r a b (.inr (j.natAdd a)) = (0, direction (.inr j)) := by
  simp [axes]

@[simp] theorem rates_front_time (c : ℝ) (i : Fin l) :
    rates l r a b c (.inl (i.castAdd r)) = 1 - c := by
  simp [rates]

@[simp] theorem rates_back_time (c : ℝ) (j : Fin r) :
    rates l r a b c (.inl (j.natAdd l)) = c := by
  simp [rates]

@[simp] theorem rates_height (c : ℝ) (i : Fin (a + b)) :
    rates l r a b c (.inr i) = 1 := rfl

theorem prod_rates (l r a b : ℕ) (c : ℝ) :
    (∏ i, rates l r a b c i) = weight l r c := by
  rw [Fintype.prod_sum_type, Fin.prod_univ_add]
  simp [weight]

end GlobalResolutions.Kernel.Upper
