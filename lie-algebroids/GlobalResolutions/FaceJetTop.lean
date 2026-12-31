module

public import GlobalResolutions.BarFaces
public import GlobalResolutions.IgusaTop

@[expose] public section

/-!
# Face pullbacks in a top coefficient

Apply the face to each sampled point and its linear part to each tangent.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N d m p : ℕ} {E A V : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {q : Fin N → ℕ}

/-- Pulling back the letters gives the same evaluation as mapping their jets. -/
theorem jetTop_face (f : ∀ i, Coefficient E A d (q i)) (r : ℕ) (x : E)
    (v : Fin N ⊕ Fin m → V) (e : Bar.Face (d + 1) (p + 1)) (t : Fin N → TangentJet V p) :
    jetTop f r x v (fun i => (e.map (t i).1, e.linear.comp (t i).2)) =
      jetTop (fun i => e.pullForm (f i)) r x v t := rfl

end GlobalResolutions.Kernel.TimeShuffle.Raw
