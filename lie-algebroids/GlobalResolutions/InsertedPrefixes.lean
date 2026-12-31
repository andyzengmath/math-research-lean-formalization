module

public import GlobalResolutions.InsertedLetters
public import GlobalResolutions.InsertedSigns
public import GlobalResolutions.InsertedValues
public import GlobalResolutions.FunctionSuspended

@[expose] public section

/-!
# Prefix degrees and the suspended scalar integral

The suspended total degree of a prefix gives the original bar sign.
Its suspended form degree gives the sign in the scalar equation.
-/

open GlobalResolutions.Kernel.Twist GlobalResolutions.Kernel.TimeShuffle

namespace GlobalResolutions.Kernel.Bar.Inserted

open FunctionWord

variable {k d N : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private theorem weight_eq_sum (l : List (ℤ × ℕ)) :
    weight l = (l.map fun a => a.1 - 1).sum := by
  induction l with
  | nil => simp [weight]
  | cons a l ih =>
    simp [weight] at ih ⊢
    omega

theorem weight_take (m : Fin k → ℤ) (f : Input k → Forms E A (d + 1)) (j : Counts k)
    (a : Fin (blocks j).length → Fin (d + 2)) (s : ℕ) :
    weight (degrees ((letters m f j a).take s)) = prefixDegree m j s := by
  rw [weight_eq_sum, letters, degrees, List.map_take, List.map_take,
    List.map_ofFn, List.map_ofFn, List.sum_take_ofFn, prefixDegree_eq_slots]
  rfl

theorem excess_take (v : Fin N → Letter E A d) (i : Fin N) :
    excess (degrees ((List.ofFn v).take i.val)) =
      Raw.suspendedPrefix (fun j => (v j).2.1.val) i := by
  rw [degrees, List.map_take, List.map_ofFn, excess, List.length_take,
    List.length_ofFn, min_eq_left i.isLt.le, Raw.suspendedPrefix_eq]
  exact congrArg (fun n : ℕ => (n : ℤ) - i.val)
    (ord_take_ofFn (fun j => (v j).1) (fun j => (v j).2.1.val) i)

theorem suspended_scalar (w : List (Letter E A d)) (x : E) :
    suspended w x = (-1 : ℝ) ^ crossing (degrees w) • scalar w x := by
  rw [← List.ofFn_get w, suspended, degrees_ofFn, raw_ofFn, scalar_ofFn,
    cost_sign, Raw.wordIntegral, mul_smul]
  rfl

end GlobalResolutions.Kernel.Bar.Inserted
