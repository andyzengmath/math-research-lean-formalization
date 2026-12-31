module

public import GlobalResolutions.InsertedCups
public import GlobalResolutions.InsertedChangedValues
public import GlobalResolutions.ScalarAllDimensions

@[expose] public section

/-!
# Applying the scalar equation to the assigned fields

The word length counts all occurrences of all inputs. It is independent
of the dimension of the simplex on which the fields are evaluated.
-/

open GlobalResolutions.Kernel.Twist GlobalResolutions.Kernel.TimeShuffle

noncomputable section

namespace GlobalResolutions.Kernel.Bar.Inserted

open FunctionWord

variable {N n d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Sum the two input operations, retaining the ordinary prefix signs. -/
def scalarInput (v : Fin N → Letter E A d) (x : E)
    (hr : ∀ i, (v i).2.1.val + 1 ≤ d + 1)
    (hj : ∀ i : Fin (N - 1), (v (first i)).2.1.val + (v (second i)).2.1.val ≤ d + 1) : A :=
  (∑ i, (-1 : ℝ) ^ excess (degrees ((List.ofFn v).take i.val)) • raisedValue v i (hr i) x) +
    ∑ i : Fin (N - 1), (-1 : ℝ) ^ excess (degrees ((List.ofFn v).take (i.val + 1))) •
      mergedValue v i (hj i) x

/-- Sum all omissions and all products at a proper cut of the word. -/
def scalarOutput (v : Fin N → Letter E A d) (x : E) : A :=
  Raw.Scalar.omissions (q := fun i => (v i).2.1.val) (fun i => chosen (v i)) x +
    ∑ i : Fin (N - 1), (-1 : ℝ) ^ excess (degrees ((List.ofFn v).take (i.val + 1))) •
      ∑ r, splitValue (List.ofFn v) x (i.val + 1) r

theorem splitValue_eq (v : Fin (n + 1) → Letter E A d) (x : E) (i : Fin n) (r : Fin (d + 2)) :
    splitValue (List.ofFn v) x (i.val + 1) r =
      Raw.Scalar.cutAt (q := fun j => (v j).2.1.val) (fun j => chosen (v j)) x i r :=
  split_value (Upper.split_length i.succ.castSucc) (Upper.split_length r) v x

variable [CompleteSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}

/-- Apply the scalar identity after indexing the letters by the length of the word. -/
theorem scalar_equation (v : Fin N → Letter E A d) (hn : 0 < N)
    (hf : ∀ i, SmoothForm P (chosen (v i))) (hx : x ∈ P)
    (hr : ∀ i, (v i).2.1.val + 1 ≤ d + 1)
    (hj : ∀ i : Fin (N - 1), (v (first i)).2.1.val + (v (second i)).2.1.val ≤ d + 1) :
    scalarOutput v x = scalarInput v x hr hj := by
  cases N with
  | zero => omega
  | succ n =>
    have hi (i : Fin n) : excess (degrees ((List.ofFn v).take (i.val + 1))) =
        Raw.suspendedPrefix (fun j => (v j).2.1.val) i.succ := excess_take v i.succ
    have hm (i : Fin n) : mergedValue v i (hj i) x =
        Raw.wordIntegral (Raw.mergedWord (q := fun j => (v j).2.1.val)
          (fun j => chosen (v j)) i) x := mergedValue_eq v i (hj i) x
    simp only [scalarOutput, scalarInput, splitValue_eq,
      ← Raw.Scalar.orderedCup_sum, hi, excess_take, raisedValue_eq, hm]
    exact Raw.Scalar.bar_equation hf hx

end GlobalResolutions.Kernel.Bar.Inserted
