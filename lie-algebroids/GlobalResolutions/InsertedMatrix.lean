module

public import GlobalResolutions.InsertedDegrees
public import GlobalResolutions.TwistSigns

@[expose] public section

/-!
# The suspended matrix exponent in slot order

Each matrix crosses all later suspended scalar forms. A function has
suspended degree −1, so crossing it contributes −u to the exponent
for a matrix of internal degree u.
-/

namespace GlobalResolutions.Kernel.Bar.Inserted

open FunctionWord

variable {n : ℕ}

private theorem excess_ofFn (m : Fin n → ℤ) (q : Fin n → ℕ) :
    excess (List.ofFn fun i => (m i, q i)) = ∑ i, ((q i : ℤ) - 1) := by
  simp [excess, ord_ofFn, Finset.sum_sub_distrib]

/-- The pairwise exponent in Section 9, including ordinary degree zero. -/
theorem crossing_ofFn (m : Fin n → ℤ) (q : Fin n → ℕ) :
    crossing (List.ofFn fun i => (m i, q i)) =
      ∑ i, ∑ j ∈ Finset.Ioi i, (m i - (q i : ℤ)) * ((q j : ℤ) - 1) := by
  induction n with
  | zero => simp [crossing]
  | succ n ih =>
    rw [List.ofFn_succ, crossing, excess_ofFn, Finset.mul_sum,
      ih (fun i => m i.succ) (fun i => q i.succ)]
    simp only [← Finset.filter_lt_eq_Ioi, Finset.sum_filter, Fin.sum_univ_succ]
    simp

/-- For positive form degrees the two integer exponents agree exactly. -/
theorem crossing_succ (r : Fin n → ℕ) (u : Fin n → ℤ) :
    crossing (List.ofFn fun i => (((r i + 1 : ℕ) : ℤ) + u i, r i + 1)) =
      Twist.suspendedMatrixSign r u := by
  rw [crossing_ofFn, Twist.suspendedMatrixSign]
  simp

end GlobalResolutions.Kernel.Bar.Inserted
