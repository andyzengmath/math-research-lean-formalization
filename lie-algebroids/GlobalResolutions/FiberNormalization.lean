module

public import GlobalResolutions.FiberForm
public import GlobalResolutions.CEFormSign

@[expose] public section

/-!
# Contraction with a normalized dual label

The single suspension sign can be put on the label or on the value
of the ordinary contraction.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A X T G U : Type*} [CommRing A] [AddCommGroup G] [Module A G]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {k : ℕ} {χ : X → T → A →+* ℝ}

theorem Fiber.test_xi (χ : A →+* ℝ) (i : ℕ) (l : G →ₗ[A] A) :
    Fiber.test χ (xi i l) = normSign i • Fiber.test χ l := by
  apply Fiber.covector_ext
  intro g
  rw [Fiber.test_sectionValue, xi_apply, map_zsmul, LinearMap.smul_apply,
    Fiber.test_sectionValue]

theorem FiberForm.contract_xi (b : FiberForm χ G U k) (i : ℕ) (l : G →ₗ[A] A)
    (x : X) (t : T) (v : Fin k → U) :
    FiberForm.contract b (xi i l) x t v = normSign i • FiberForm.contract b l x t v := by
  rw [FiberForm.contract, Fiber.test_xi, LinearMap.smul_apply]
  rfl

end GlobalResolutions.Kernel.CE
