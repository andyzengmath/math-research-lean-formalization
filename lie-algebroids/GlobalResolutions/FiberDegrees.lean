module

public import GlobalResolutions.FamilyFiber
public import GlobalResolutions.GlobalFiber

@[expose] public section

/-!
# Endpoint degrees of relative fiber forms

Above the simplex dimension both the scalar tensor factor and the
fiber-valued fields vanish. In degree zero evaluation uses the value
of the scalar function at the same point as the section.
-/

open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped TensorProduct ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {p k : ℕ}

/-- Alternation forces every field of degree greater than the dimension to vanish. -/
theorem FiberForm.above {A X T G : Type*} [CommRing A] [AddCommGroup G] [Module A G]
    {χ : X → T → A →+* ℝ} (hk : p < k) (b : FiberForm χ G (Times p) k) : b = 0 := by
  funext x t
  apply (Pi.basisFun ℝ (Fin p)).ext_alternating
  intro v hv
  exact (not_le.mpr hk (by simpa using Fintype.card_le_of_injective v hv)).elim

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {G : Type*} [AddCommGroup G] [Module C^∞⟮I, N; ℝ⟯ G]

section Parameters

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : Set X} {σ : P → ↥(ordered p) → N} (h : Joint I σ)

theorem familyTensor_above (hk : p < k) (z : G ⊗[C^∞⟮I, N; ℝ⟯] familyPart h k) :
    z = 0 := by
  have : Subsingleton (familyPart h k) := ⟨fun m n => familyRead_ext h k m n fun x t v =>
    (ScalarFamily.value_above hk x t v m.val).trans (ScalarFamily.value_above hk x t v n.val).symm⟩
  exact Subsingleton.elim _ _

theorem familyForm_tmul_zero (g : G) (m : familyPart h 0) (x : P) (t : ordered p)
    (v : Fin 0 → Times p) :
    familyForm h 0 (g ⊗ₜ[C^∞⟮I, N; ℝ⟯] m) x t v =
      (ScalarFamily.point x t).hom m.val • Fiber.sectionValue (fiberPoint I (σ x t)) g := by
  rw [familyForm_tmul, ScalarFamily.value_zero]

end Parameters

variable {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    {J : ModelWithCorners ℝ D K} {σ : M → ↥(ordered p) → N} (h : ChartJoint J I σ)

theorem globalTensor_above (hk : p < k) (z : G ⊗[C^∞⟮I, N; ℝ⟯] globalPart h k) :
    z = 0 := by
  have : Subsingleton (globalPart h k) := ⟨fun m n => globalRead_ext h k m n fun x t v =>
    (ManifoldScalar.value_above hk x t v m.val).trans
      (ManifoldScalar.value_above hk x t v n.val).symm⟩
  exact Subsingleton.elim _ _

theorem globalForm_tmul_zero (g : G) (m : globalPart h 0) (x : M) (t : ordered p)
    (v : Fin 0 → Times p) :
    globalForm h 0 (g ⊗ₜ[C^∞⟮I, N; ℝ⟯] m) x t v =
      (ManifoldScalar.point J x t).hom m.val • Fiber.sectionValue (fiberPoint I (σ x t)) g := by
  rw [globalForm_tmul, ManifoldScalar.value_zero]

end GlobalResolutions.Kernel.CE
