module

public import GlobalResolutions.TwistSelection
public import GlobalResolutions.FormWordProducts

@[expose] public section

/-!
# Integrating an encoded word

The code retains the actual order of slots and their coefficients. Changing
the alphabet or casting the length in this description leaves the integral
on the ordered simplex times the cube unchanged.
-/

open MeasureTheory

noncomputable section

namespace GlobalResolutions.Kernel.Twist

open TimeShuffle
open NormalSeries.WordCount.Word (extra)

variable {H I J E A : Type*} {N M d k : ℕ} [NormedRing A] [NormedAlgebra ℝ A]

/-- Signed integral before grouping by connection count. -/
def signedIntegral {r : I → ℕ} (f : ∀ i, Coefficient E A d (r i))
    (l : Fin N → I) (a : ℕ) (x : E) : A :=
  ∫ t, topValue f l (chenExponent (r ∘ l) + a) x t ∂measure N d

theorem signedIntegral_cast {r : I → ℕ} (f : ∀ i, Coefficient E A d (r i))
    (l : Fin M → I) (e : N = M) (a : ℕ) :
    signedIntegral f (fun i => l (Fin.cast e i)) a = signedIntegral f l a := by
  subst M
  rfl

/-- Reindex a family of alternating forms along a degree-preserving map. -/
def relabel {r : I → ℕ} (f : ∀ i, Coefficient E A d (r i)) (π : J → I)
    {s : J → ℕ} (hs : ∀ j, s j = r (π j)) (j : J) : Coefficient E A d (s j) :=
  cast (congrArg (Coefficient E A d) (hs j).symm) (f (π j))

theorem signedIntegral_relabel {r : I → ℕ} (f : ∀ i, Coefficient E A d (r i))
    (π : J → I) {s : J → ℕ} (hs : ∀ j, s j = r (π j)) (l : Fin N → J) (a : ℕ) :
    signedIntegral (relabel f π hs) l a = signedIntegral f (π ∘ l) a := by
  have he : s = r ∘ π := funext hs
  subst s
  rfl

variable (f : ∀ a : Component I d, Coefficient E A d a.2.val)

theorem extra_component (u : I ⊕ Component I d) :
    extra degree u = (component u).2.val := by
  cases u <;> rfl

/-- Use the given one-form at connection slots and the specified positive
component elsewhere. This is also defined on the unused marked labels. -/
def coefficient (u : I ⊕ Component I d) : Coefficient E A d (extra degree u) :=
  relabel (r := fun a : Component I d => a.2.val) f component extra_component u

theorem local_coefficient [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    (hf : LocalCoefficients (r := fun a : Component I d => a.2.val) P f) :
    LocalCoefficients (r := extra degree) P (coefficient f) := by
  rintro (i | a)
  · exact hf (i, 0)
  · exact hf a

namespace WordFamily

variable {special : I → Bool} [Finite I] (F : WordFamily H I special d k) (fallback : I)

/-- Every selected integral is the signed integral of the original list
of homogeneous forms, on the same ordered time domain. -/
theorem selected_eq (h : H) :
    (F.series fallback).selected (coefficient f) (F.equiv fallback h) =
      signedIntegral (r := fun a : Component I d => a.2.val) f (F.word h).slot (F.sign h) := by
  change signedIntegral (r := extra degree) (coefficient f)
    ((F.word h).code.letter ((F.series fallback).connection (F.word h).connections
      (F.word h).code))
    ((F.series fallback).phase (F.word h).connections (F.word h).code) = _
  rw [F.connection_eq, F.phase_eq]
  unfold coefficient
  rw [signedIntegral_relabel, (F.word h).component_slots]
  exact signedIntegral_cast (r := fun a : Component I d => a.2.val) f _ (F.word h).length_eq _

end WordFamily

end GlobalResolutions.Kernel.Twist
