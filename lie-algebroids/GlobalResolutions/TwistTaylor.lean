module

public import GlobalResolutions.TwistHistory
public import GlobalResolutions.TwistIntegrals

@[expose] public section

/-!
# The framed object and Taylor series in positive simplex dimension

For each tuple (j₀,…,jₖ) evaluate the ordered word of structure forms and
morphisms. Its homogeneous expansion uses all form degrees, including zero.
Only in the proof do we pass to the selected codes of the normal estimate.
-/

open MeasureTheory

noncomputable section

namespace GlobalResolutions.Kernel.Twist

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {k d : ℕ}
    (m : Fin k → ℤ) (f : Components (Input k) E A d)

/-- One tuple of block lengths in the unsuspended Taylor series.
For an object we exclude the empty word by assigning it zero. -/
def blockTerm (j : Fin (k + 1) → ℕ) : E → A :=
  fullWord f (input j) (slotDegree j m) (chi j m)

/-- The series of Section 9 before adding the identity one-cochain in arity zero. -/
def taylor (x : E) : A := ∑' j, blockTerm m f j x

/-- One homogeneous contribution in a nonempty word of positive forms. -/
def term (h : History d k) : E → A :=
  positiveTerm f (input h.1) (slotDegree h.1 m) (chi h.1 m) h.2.val

theorem blockTerm_eq (j : Fin (k + 1) → ℕ) (x : E) :
    blockTerm m f j x = ∑ r : Profile d (blocks j).length, term m f ⟨j, r⟩ x :=
  fullWord_eq f (input j) (slotDegree j m) (chi j m) x

/-- Insertion and matrix signs in the unsuspended formula agree with the
suspended integral on the entire ordered-time and cube domain. -/
theorem term_eq_signed (h : History d k) :
    term m f h = signedIntegral (r := fun a : Component (Input k) d => a.2.val)
      (positiveForm f) h.word.slot (h.exponent m) := by
  funext x
  exact (integral_phase (deg := fun a : Component (Input k) d => a.2.val)
    (positiveForm f) (fun i => (input h.1 i, h.2.val i)) (internalDegree h.1 m h.2.val)
    (chi h.1 m) x).symm

/-- The bijection of histories with codes preserves the signed integrals
term by term, even for equal matrix coefficients in different histories. -/
theorem term_eq_selected (h : History d k) :
    term m f h = ((histories d m).series (.inl 0)).selected
      (coefficient (positiveForm f)) (historyEquiv d m h) :=
  (term_eq_signed m f h).trans
    ((histories d m).selected_eq (positiveForm f) (.inl 0) h).symm

end GlobalResolutions.Kernel.Twist
