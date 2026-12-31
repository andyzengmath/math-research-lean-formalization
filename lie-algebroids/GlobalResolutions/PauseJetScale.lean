module

public import GlobalResolutions.PauseDerivative
public import GlobalResolutions.ScaleJetTop
public import GlobalResolutions.FaceJetTop

@[expose] public section

/-!
# Time scaling on the jets of a pulled-back word

The common change of time moves from the jets to the direction
labels. Its total factor is the positive time Jacobian.
-/

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin N → ℕ}

/-- Value and derivative in the times and shared heights of the word. -/
def slotJet (i : Fin N) (w : Times N × Times m) : TangentJet (Times N × Times m) m :=
  (slotPath m i w, fderiv ℝ (slotPath m i) w)

theorem topValue_jet (f : ∀ i, Coefficient E A m (q i)) (r : ℕ) (x : E)
    (w : Times N × Times m) :
    topValue f r x w = jetTop f r x direction (fun i => slotJet i w) := rfl

/-- A time change scales the time directions and fixes every height direction. -/
theorem scale_direction (N m : ℕ) :
    Pause.scale N m ∘ direction =
      fun a => Sum.elim (fun _ => Pause.speed m) (fun _ => (1 : ℝ)) a • direction a := by
  funext a
  cases a with
  | inl i => simp [Pause.scale_apply, direction]
  | inr j => simp [Pause.scale_apply, direction]

/-- Pull back every letter by the face map and extract the full time factor. -/
theorem jetTop_scaled_face (f : ∀ i, Coefficient E A (m + 1) (q i)) (r : ℕ) (x : E)
    (e : Bar.Face (m + 2) (m + 1)) (t : Fin N → TangentJet (Times N × Times m) m) :
    jetTop f r x direction (fun i =>
        (e.map (t i).1, e.linear.comp ((t i).2.comp (Pause.scale N m)))) =
      Pause.speed m ^ N • jetTop (fun i => e.pullForm (f i)) r x direction t := by
  refine (jetTop_face f r x direction e
    (fun i => ((t i).1, (t i).2.comp (Pause.scale N m)))).trans ?_
  change jetTop (fun i => e.pullForm (f i)) r x (Pause.scale N m ∘ direction) t = _
  rw [scale_direction, jetTop_scale_times]

end GlobalResolutions.Kernel.TimeShuffle.Raw
