module

public import GlobalResolutions.InsertedValues
public import GlobalResolutions.InsertedDegrees
public import GlobalResolutions.FunctionSuspended
public import GlobalResolutions.ScalarCut

@[expose] public section

/-!
# Restricting an inserted word to the faces of a cut

The first letters restrict to the front face and the remaining letters
to the back face. A nonzero factor determines its face dimension, even
when the face is a vertex.
-/

namespace GlobalResolutions.Kernel.Bar.Inserted

open FunctionWord TimeShuffle

variable {N l r a b d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem split_value (h : l + r = N) (u : a + b = d + 1) (v : Fin N → Letter E A d) (x : E) :
    faceValue (Upper.castTarget u (Face.front a b)) ((List.ofFn v).take l) x *
      faceValue (Upper.castTarget u (Face.back a b)) ((List.ofFn v).drop l) x =
    Raw.Scalar.splitProduct h u (q := fun i => (v i).2.1.val)
      (fun i => (v i).2.2 (v i).2.1) x := by
  subst N
  rw [List.ofFn_add, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
    faceValue_ofFn, faceValue_ofFn]
  rfl

theorem faceValue_degree (e : Face (d + 1) a) (w : List (Letter E A d)) (x : E)
    (hv : faceValue e w x ≠ 0) : 1 + excess (degrees w) = (a : ℤ) := by
  unfold faceValue at hv
  have h := Raw.Scalar.component_degree hv
  rw [Raw.Cut.surplus_eq] at h
  rw [← List.ofFn_get w, degrees_ofFn, excess, ord_ofFn, List.length_ofFn]
  exact h

end GlobalResolutions.Kernel.Bar.Inserted
