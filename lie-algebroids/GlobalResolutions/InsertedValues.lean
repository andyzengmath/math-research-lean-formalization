module

public import GlobalResolutions.FunctionIntegral
public import GlobalResolutions.ScalarComponent

@[expose] public section

/-!
# Scalar values of a list of inserted letters

Passing between an indexed table and its list representation preserves
each selected form. A face may be a vertex.
-/

open GlobalResolutions.Kernel.Twist GlobalResolutions.Kernel.TimeShuffle

noncomputable section

namespace GlobalResolutions.Kernel.Bar.Inserted

open FunctionWord

variable {d p N : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Evaluate the selected forms on a face, retaining the degrees on the original simplex. -/
def faceValue (e : Face (d + 1) p) (w : List (Letter E A d)) (x : E) : A :=
  Raw.Scalar.component (q := fun i => (w.get i).2.1.val)
    (fun i => e.pullForm ((w.get i).2.2 (w.get i).2.1)) x

theorem faceValue_ofFn (e : Face (d + 1) p) (v : Fin N → Letter E A d) (x : E) :
    faceValue e (List.ofFn v) x =
      Raw.Scalar.component (q := fun i => (v i).2.1.val)
        (fun i => e.pullForm ((v i).2.2 (v i).2.1)) x :=
  on_ofFn (fun {n} (u : Fin n → Letter E A d) => Raw.Scalar.component (q := fun i => (u i).2.1.val)
    (fun i => e.pullForm ((u i).2.2 (u i).2.1)) x) v

/-- Use the selected homogeneous forms in their original order. -/
def scalar (w : List (Letter E A d)) (x : E) : A :=
  Raw.wordIntegral (q := fun i => (w.get i).2.1.val)
    (fun i => (w.get i).2.2 (w.get i).2.1) x

theorem scalar_ofFn (v : Fin N → Letter E A d) (x : E) :
    scalar (List.ofFn v) x =
      Raw.wordIntegral (q := fun i => (v i).2.1.val)
        (fun i => (v i).2.2 (v i).2.1) x :=
  on_ofFn (fun {n} (u : Fin n → Letter E A d) => Raw.wordIntegral (q := fun i => (u i).2.1.val)
    (fun i => (u i).2.2 (u i).2.1) x) v

end GlobalResolutions.Kernel.Bar.Inserted
