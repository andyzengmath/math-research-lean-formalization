module

public import GlobalResolutions.FiberCoordinates

@[expose] public section

/-!
# The range of smooth projected coordinates

When smoothness is tested in a finite free presentation, the ambient
alternating field must be smooth and fixed by the evaluated projection.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE.FiberForm

variable {A X T G U Z : Type*} [CommRing A] [AddCommGroup G] [Module A G]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {k n : ℕ} {χ : X → T → A →+* ℝ}
    {i : G →ₗ[A] Fin n → A} {r : (Fin n → A) →ₗ[A] G}

theorem existsUnique_projected_iff (hi : r.comp i = LinearMap.id)
    {smooth : FiberForm χ G U k → Prop} (e : Z ≃ { b : FiberForm χ G U k // smooth b })
    (regular : (X → T → U [⋀^Fin k]→L[ℝ] (Fin n → ℝ)) → Prop)
    (hs : ∀ b, smooth b ↔ ∃ H, regular H ∧ ∀ x t v, coordinates i b x t v = H x t v)
    (H : X → T → U [⋀^Fin k]→L[ℝ] (Fin n → ℝ)) :
    (∃! z, ∀ x t v, coordinates i (e z).val x t v = H x t v) ↔
      regular H ∧ ∀ x t v, Matrix.toLin' ((χ x t).mapMatrix (Bar.ProjectiveFrame.projection i r))
        (H x t v) = H x t v := by
  constructor
  · rintro ⟨z, hz, _⟩
    obtain ⟨B, hb, he⟩ := (hs _).mp (e z).property
    have h : H = B := funext fun x => funext fun t => ContinuousAlternatingMap.ext
      fun v => (hz x t v).symm.trans (he x t v)
    refine ⟨h.symm ▸ hb, fun x t v => ?_⟩
    rw [← hz]
    exact coordinates_fixed hi _ x t v
  · rintro ⟨hH, hp⟩
    obtain ⟨b, hb, unique⟩ := (existsUnique_coordinates_iff (χ := χ) hi H).mpr hp
    obtain ⟨z, hz⟩ := e.surjective ⟨b, (hs b).mpr ⟨H, hH, hb⟩⟩
    refine ⟨z, ?_, fun y hy => e.injective ?_⟩
    · intro x t v
      rw [hz]
      exact hb x t v
    · rw [hz]
      exact Subtype.ext (unique _ hy)

end GlobalResolutions.Kernel.CE.FiberForm
