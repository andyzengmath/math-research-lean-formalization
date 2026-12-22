import GlobalResolutions

/-!
# Free section anchors on countably many generators

Run from the companion using the Lake environment after building the library.
-/

open GlobalResolutions.Smooth
open GlobalResolutions.Affine
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.AnchorExamples

/-- A section with no support restriction pairs with the zeroth copy of
the affine partial derivative. Testing on x recovers its zeroth component. -/
theorem countable_coordinate (s : ℕ → A) :
    freeSectionAnchor ((Finsupp.lsingle (0 : ℕ)).compDer dx) s x = s 0 := by
  rw [freeSectionAnchor_single]
  change s 0 * dx x = s 0
  rw [dx_x, mul_one]

theorem countable_nonzero :
    freeSectionAnchor ((Finsupp.lsingle (0 : ℕ)).compDer dx) (fun _ => 1) ≠ 0 := by
  intro h
  have hv := countable_coordinate (fun _ => 1)
  rw [h] at hv
  exact zero_ne_one (congrArg (fun f : A => f.1 (0, 0)) hv)

/-- There are no coordinate images in dimension zero. -/
theorem point_support (U : Set (Fin 0 → ℝ)) (hU : IsOpen U)
    (Q : Derivation ℝ (chart U) (ℕ →₀ chart U)) (f : chart U) : Q f = 0 := by
  have h := support_subset_coordinates hU Q f
  simpa [coordinateSupport] using h

/-- Section coefficients away from the evaluation point cannot change
the vector field there, even for countably many generators. -/
theorem section_value {I : Type*} [Fintype I] [DecidableEq I]
    {U : Set (I → ℝ)} (hU : IsOpen U) (Q : Derivation ℝ (chart U) (ℕ →₀ chart U))
    (s t : ℕ → chart U) (p : U) (hst : ∀ j, (s j).1 p = (t j).1 p)
    (f : (I → ℝ) → ℝ) (hf : ContDiffOn ℝ ∞ f U) :
    (freeSectionAnchor Q s (onChart f hf)).1 p =
      (freeSectionAnchor Q t (onChart f hf)).1 p := by
  rw [freeSectionAnchor_eq_fderiv hU, freeSectionAnchor_eq_fderiv hU, funext hst]

#print axioms countable_coordinate
#print axioms countable_nonzero
#print axioms point_support
#print axioms section_value

end GlobalResolutions.AnchorExamples
