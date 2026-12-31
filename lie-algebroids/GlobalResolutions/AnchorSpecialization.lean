module

public import GlobalResolutions.SmoothPoint
public import GlobalResolutions.MCAnchorDerivation

@[expose] public section

/-!
# The anchor on point fibers

An additive section anchor compatible with evaluation of coefficients
extends uniquely to a real linear map on each tensor fiber. An anchor
with values in smooth vector fields has this compatibility by linearity.
-/

open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {G : Type*} [AddCommGroup G] [Module C^∞⟮I, N; ℝ⟯ G]

section Pointwise

variable (ρ₀ : ∀ y : N, G →+ TangentSpace I y)
    (hρ : ∀ y (a : C^∞⟮I, N; ℝ⟯) g, ρ₀ y (a • g) = a y • ρ₀ y g)

/-- Extend scalars along evaluation at each base point. -/
def specializeAnchor (y : N) : Fiber (fiberPoint I y) G →ₗ[ℝ] TangentSpace I y := by
  let : Algebra C^∞⟮I, N; ℝ⟯ ℝ := (fiberPoint I y).toAlgebra
  let : Module C^∞⟮I, N; ℝ⟯ (TangentSpace I y) := Module.compHom _ (fiberPoint I y)
  have : IsScalarTower C^∞⟮I, N; ℝ⟯ ℝ (TangentSpace I y) := IsScalarTower.of_compHom _ _ _
  let f : G →ₗ[C^∞⟮I, N; ℝ⟯] TangentSpace I y := { ρ₀ y with map_smul' := hρ y }
  exact f.liftBaseChange ℝ

theorem specializeAnchor_sectionValue (y : N) (g : G) :
    specializeAnchor ρ₀ hρ y (Fiber.sectionValue (fiberPoint I y) g) = ρ₀ y g := by
  change (1 : ℝ) • ρ₀ y g = ρ₀ y g
  exact one_smul _ _

theorem specializeAnchor_unique (ρ : ∀ y : N, Fiber (fiberPoint I y) G →ₗ[ℝ] TangentSpace I y)
    (he : ∀ y g, ρ y (Fiber.sectionValue (fiberPoint I y) g) = ρ₀ y g) :
    ρ = specializeAnchor ρ₀ hρ := by
  funext y
  let : Algebra C^∞⟮I, N; ℝ⟯ ℝ := (fiberPoint I y).toAlgebra
  let : Module C^∞⟮I, N; ℝ⟯ (TangentSpace I y) := Module.compHom _ (fiberPoint I y)
  have : IsScalarTower C^∞⟮I, N; ℝ⟯ ℝ (TangentSpace I y) := IsScalarTower.of_compHom _ _ _
  apply (LinearMap.liftBaseChangeEquiv (R := C^∞⟮I, N; ℝ⟯) (M := G)
    (N := TangentSpace I y) ℝ).symm.injective
  exact LinearMap.ext fun g => (he y g).trans (specializeAnchor_sectionValue ρ₀ hρ y g).symm

end Pointwise

variable [IsManifold I 1 N]
    (ρ : G →ₗ[C^∞⟮I, N; ℝ⟯] Cₛ^∞⟮I; F, (TangentSpace I : N → Type _)⟯)

/-- Evaluate the anchored smooth vector field at a base point. -/
def evaluatedAnchor (y : N) : G →+ TangentSpace I y :=
  AddMonoidHom.mk' (fun g => ρ g y) (fun g h => DFunLike.congr_fun (map_add ρ g h) y)

theorem evaluatedAnchor_smul (y : N) (a : C^∞⟮I, N; ℝ⟯) (g : G) :
    evaluatedAnchor ρ y (a • g) = a y • evaluatedAnchor ρ y g := by
  change ρ (a • g) y = a y • ρ g y
  rw [map_smul, section_smul_apply]

/-- The intrinsic fiber anchor of a smooth section anchor. -/
def anchorOfSections (y : N) : Fiber (fiberPoint I y) G →ₗ[ℝ] TangentSpace I y :=
  specializeAnchor (evaluatedAnchor ρ) (evaluatedAnchor_smul ρ) y

theorem anchorOfSections_sectionValue (y : N) (g : G) :
    anchorOfSections ρ y (Fiber.sectionValue (fiberPoint I y) g) = ρ g y :=
  specializeAnchor_sectionValue (evaluatedAnchor ρ) (evaluatedAnchor_smul ρ) y g

theorem anchorOfSections_unique (L : ∀ y : N, Fiber (fiberPoint I y) G →ₗ[ℝ] TangentSpace I y)
    (he : ∀ y g, L y (Fiber.sectionValue (fiberPoint I y) g) = ρ g y) :
    L = anchorOfSections ρ :=
  specializeAnchor_unique (evaluatedAnchor ρ) (evaluatedAnchor_smul ρ) L he

theorem anchorFunction_anchorOfSections (a : C^∞⟮I, N; ℝ⟯) (y : N) (g : G) :
    anchorFunction (anchorOfSections ρ) a y (Fiber.sectionValue (fiberPoint I y) g) =
      mfderiv I 𝓘(ℝ, ℝ) a y (ρ g y) := by
  rw [anchorFunction_apply, anchorOfSections_sectionValue]

end GlobalResolutions.Kernel.CE
