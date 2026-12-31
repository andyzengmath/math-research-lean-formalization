module

public import GlobalResolutions.InsertedValues
public import GlobalResolutions.InsertedSigns
public import GlobalResolutions.FunctionSuspended
public import GlobalResolutions.FunctionCuts
public import GlobalResolutions.ScalarOperations

@[expose] public section

/-!
# An inserted word restricted to a face

Retain the original degrees under pullback. Unsuspension of the
morphisms and the crossing of the coefficients past later forms
contribute the same two signs on every face.
-/

open GlobalResolutions.Kernel.Twist GlobalResolutions.Kernel.TimeShuffle

namespace GlobalResolutions.Kernel.Bar.Inserted

open FunctionWord

variable {k d p : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private theorem crossing_single (w : List (Letter E A d)) (h : w.length = 1) :
    crossing (degrees w) = 0 := by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h
  simp [degrees, crossing, excess, ord]

/-- On a vertex only a single letter can contribute. Both signs are then trivial. -/
theorem face_expanded (e : Face (d + 1) p) (m : Fin k → ℤ)
    (f : Input k → Forms E A (d + 1)) (j : Counts k)
    (a : Fin (blocks j).length → Fin (d + 2)) (hj : 0 < (blocks j).length) (x : E) :
    e.originalExpanded m f ⟨j, a⟩ x =
      (-1 : ℝ) ^ bare m • (-1 : ℝ) ^ crossing (degrees (letters m f j a)) •
        faceValue e (letters m f j a) x := by
  cases p with
  | zero =>
    by_cases h : (blocks j).length = 1
    · rw [crossing_single _ (by simp [letters, h]), bare_single m j h, letters, faceValue_ofFn]
      simp only [Face.originalExpanded, chi_unary m j h, zpow_zero, one_smul]
      rfl
    · rw [letters, faceValue_ofFn, Raw.Scalar.component_vertex_zero _ _ h]
      simp only [Face.originalExpanded, dite_eq_right h, smul_zero]
  | succ p =>
    have hs := cost_sign (slotDegree j m) (fun i => (a i).val)
    rw [cost_ofFn] at hs
    change (-1 : ℝ) ^ ((↑(∑ b, (a b).val) : ℤ) + inserted m j +
      ∑ i, ∑ k ∈ Finset.Ioi i, (slotDegree j m i - (a i).val) * (a k).val) = _ at hs
    rw [inserted_eq] at hs
    simp only [Face.originalExpanded, ite_eq_left hj]
    rw [letters, faceValue_ofFn, degrees_ofFn, Raw.Scalar.component_succ, Raw.wordIntegral,
      integral_factor]
    simp only [smul_smul, ← hs, ← FunctionWord.split_sign]

/-- The two word signs factor out of the alternating sum over all omissions. -/
theorem fullFace_expanded (m : Fin k → ℤ) (f : Input k → Forms E A (d + 1))
    (j : Counts k) (a : Fin (blocks j).length → Fin (d + 2))
    (hj : 0 < (blocks j).length) (x : E) :
    fullFaceOriginal m f ⟨j, a⟩ x =
      (-1 : ℝ) ^ bare m • (-1 : ℝ) ^ crossing (degrees (letters m f j a)) •
        Raw.Scalar.omissions (q := fun i => (a i).val) (fun i => f (input j i) (a i)) x := by
  change (∑ v : Fin (d + 2), originalFaceTerm m f (v, ⟨j, a⟩) x) = _
  trans (-1 : ℝ) ^ bare m • (-1 : ℝ) ^ crossing (degrees (letters m f j a)) •
    ∑ v : Fin (d + 2), (-1 : ℝ) ^ v.val • faceValue (Face.omitVertex v) (letters m f j a) x
  · rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [originalFaceTerm, face_expanded _ m f j a hj x, smul_comm ((-1 : ℝ) ^ v.val),
      smul_comm ((-1 : ℝ) ^ v.val)]
  · simp only [letters, faceValue_ofFn]
    rfl

end GlobalResolutions.Kernel.Bar.Inserted
