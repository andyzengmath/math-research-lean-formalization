module

public import GlobalResolutions.FiberForm

@[expose] public section

/-!
# Ambient coordinates for fiber-valued forms

A splitting identifies each tensor fiber with the image of an evaluated
projector. Its coordinate functions are the contractions with the rows
of the splitting, so the fixed columns determine the form uniquely.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE.FiberForm

variable {A X T G U : Type*} [CommRing A] [AddCommGroup G] [Module A G]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {k n : ℕ} {χ : X → T → A →+* ℝ}

/-- The ambient column of a form at a point and a tuple of directions. -/
def coordinates (i : G →ₗ[A] Fin n → A) (b : FiberForm χ G U k)
    (x : X) (t : T) (v : Fin k → U) (j : Fin n) : ℝ :=
  contract b ((LinearMap.proj j).comp i) x t v

variable {i : G →ₗ[A] Fin n → A} {r : (Fin n → A) →ₗ[A] G}

theorem coordinates_fixed (hi : r.comp i = LinearMap.id) (b : FiberForm χ G U k)
    (x : X) (t : T) (v : Fin k → U) :
    Matrix.toLin' ((χ x t).mapMatrix (Bar.ProjectiveFrame.projection i r))
      (coordinates i b x t v) = coordinates i b x t v := by
  obtain ⟨I, R, hRI, hIR, hI⟩ := Fiber.split (χ x t) hi
  have he : I (b x t v) = coordinates i b x t v := funext (hI _)
  rw [← he, ← hIR, LinearMap.comp_apply, ← LinearMap.comp_apply R I, hRI, LinearMap.id_apply]

theorem coordinates_injective (hi : r.comp i = LinearMap.id) :
    Function.Injective (coordinates (χ := χ) (U := U) (k := k) i) := by
  intro b c h
  funext x t
  apply AlternatingMap.ext
  intro v
  obtain ⟨I, R, hRI, _, hI⟩ := Fiber.split (χ x t) hi
  apply LinearMap.injective_of_comp_eq_id I R hRI
  have he : coordinates i b x t v = coordinates i c x t v := by rw [h]
  exact (funext (hI _)).trans (he.trans (funext (hI _)).symm)

/-- A continuous alternating field in the ambient space comes from a unique
fiber form precisely when each column is fixed by the evaluated projection. -/
theorem existsUnique_coordinates_iff (hi : r.comp i = LinearMap.id)
    (H : X → T → U [⋀^Fin k]→L[ℝ] (Fin n → ℝ)) :
    (∃! b : FiberForm χ G U k, ∀ x t v, coordinates i b x t v = H x t v) ↔
      ∀ x t v, Matrix.toLin' ((χ x t).mapMatrix (Bar.ProjectiveFrame.projection i r))
        (H x t v) = H x t v := by
  constructor
  · rintro ⟨b, hb, _⟩ x t v
    rw [← hb]
    exact coordinates_fixed hi b x t v
  · intro hH
    choose I R _ hIR hI using fun x t => Fiber.split (χ x t) hi
    let b : FiberForm χ G U k := fun x t => (R x t).compAlternatingMap (H x t).toAlternatingMap
    have hb (x : X) (t : T) (v : Fin k → U) : coordinates i b x t v = H x t v := by
      have he : I x t (b x t v) = coordinates i b x t v := funext (hI x t _)
      rw [← he]
      change I x t (R x t (H x t v)) = _
      rw [← LinearMap.comp_apply, hIR, hH]
    refine ⟨b, hb, fun c hc => coordinates_injective hi ?_⟩
    funext x t v
    exact (hc x t v).trans (hb x t v).symm

end GlobalResolutions.Kernel.CE.FiberForm
