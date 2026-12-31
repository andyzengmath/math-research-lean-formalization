module

public import GlobalResolutions.EndpointFactors
public import GlobalResolutions.EndpointJets
public import GlobalResolutions.EndpointValues
public import GlobalResolutions.StokesEndpoints

@[expose] public section

/-!
# The endpoint coefficients on the ordered box

A positive endpoint degree kills the trace. In degree zero the
remaining jets give the top coefficient of the shorter word.
Both identities use the derivative after restriction.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i))
    (r : ℕ) (x : E) {w : Times n × Times (m + 1)}

theorem trace_first (hw : w ∈ domain n (m + 1)) :
    timeTop theta f r x 0 w =
      vertexValue (f 0) x 0 *
        topValue (q := fun j : Fin n => q j.succ) (fun j => f j.succ) r x w := by
  rcases Nat.eq_zero_or_pos (q 0) with h | h
  · change jetTop f r x (direction ∘ faceAxis n m) (jets 0 w) = _
    have ht : jets 0 w ∘ Fin.succ = affineSamples theta 0 (sampleTimeL (m + 1)) w :=
      funext (jets_first w)
    rw [jetTop_first _ _ _ _ _ h, ht, jets_first_vertex hw.2, ← pathTop_theta]
    rfl
  · rw [timeTop_first_zero f r x h hw, vertexValue_positive _ _ _ h, zero_mul]

theorem trace_last (hw : w ∈ domain n (m + 1)) :
    timeTop theta f r x (Fin.last (n + 1)) w =
      topValue (q := fun j : Fin n => q j.castSucc) (fun j => f j.castSucc) r x w *
        vertexValue (f (Fin.last n)) x (Fin.last (m + 2)) := by
  rcases Nat.eq_zero_or_pos (q (Fin.last n)) with h | h
  · change jetTop f r x (direction ∘ faceAxis n m) (jets (Fin.last (n + 1)) w) = _
    have ht : jets (Fin.last (n + 1)) w ∘ Fin.castSucc =
        affineSamples theta 0 (sampleTimeL (m + 1)) w := funext (jets_last w)
    rw [jetTop_last _ _ _ _ _ h, ht, jets_last_vertex hw.2, ← pathTop_theta]
    rfl
  · rw [timeTop_last_zero f r x h hw, vertexValue_positive _ _ _ h, mul_zero]

end GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint
