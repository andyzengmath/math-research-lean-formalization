module

public import GlobalResolutions.FamilyFormPart
public import GlobalResolutions.FiberEquivalence

@[expose] public section

/-!
# Relative forms with values in the point fibers on parameter sets

The tensor and smooth field descriptions are equivalent in each
degree. Evaluation uses the given section and scalar form directly.
-/

open Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped TensorProduct ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {P : Set X} {p : ℕ} {σ : P → ↥(ordered p) → N}
    (h : Joint I σ)
    {G : Type*} [AddCommGroup G] [Module C^∞⟮I, N; ℝ⟯ G]

def familyForm (k : ℕ) (z : G ⊗[C^∞⟮I, N; ℝ⟯] familyPart h k) : Along I σ G k :=
  FiberForm.evaluate (fun x t => fiberPoint I (σ x t)) (familyRead h k) (familyRead_smul h k) z

theorem familyForm_tmul (k : ℕ) (g : G) (m : familyPart h k) (x : P)
    (t : ordered p) (v : Fin k → Times p) :
    familyForm h k (g ⊗ₜ[C^∞⟮I, N; ℝ⟯] m) x t v =
      ScalarFamily.value x k t v m.val • Fiber.sectionValue (fiberPoint I (σ x t)) g :=
  FiberForm.evaluate_tmul _ _ _ _ _ _ _ _

include h in
theorem familyForm_range (k : ℕ) (b : Along I σ G k) :
    (∀ l, ∃ m, ∀ x t v, familyRead h k x t m v = FiberForm.contract b l x t v) ↔
      FiberForm.SmoothOn b :=
  forall_congr' fun l => familyRead_iff h k (FiberForm.contract b l)

variable [Module.Finite C^∞⟮I, N; ℝ⟯ G] [Module.Projective C^∞⟮I, N; ℝ⟯ G]

theorem familyForm_contract (k : ℕ) (z : G ⊗[C^∞⟮I, N; ℝ⟯] familyPart h k)
    (l : G →ₗ[C^∞⟮I, N; ℝ⟯] C^∞⟮I, N; ℝ⟯) (x : P) (t : ordered p) (v : Fin k → Times p) :
    FiberForm.contract (familyForm h k z) l x t v =
      ScalarFamily.value x k t v (tensorPair _ _ _ z l).val :=
  FiberForm.contract_evaluate _ _ _ _ _ _ _ _

theorem familyForm_existsUnique_iff (k : ℕ) (b : Along I σ G k) :
    (∃! z, familyForm h k z = b) ↔ FiberForm.SmoothOn b :=
  (FiberForm.existsUnique_iff _ _ (familyRead_smul h k) (familyRead_ext h k) b).trans
    (familyForm_range h k b)

variable (G) in
def familyFormEquiv (k : ℕ) :
    G ⊗[C^∞⟮I, N; ℝ⟯] familyPart h k ≃ { b : Along I σ G k // FiberForm.SmoothOn b } :=
  FiberForm.evaluateEquiv _ _ (familyRead_smul h k) (familyRead_ext h k) (familyForm_range h k)

theorem familyFormEquiv_apply (k : ℕ) (z : G ⊗[C^∞⟮I, N; ℝ⟯] familyPart h k) :
    (familyFormEquiv h G k z).val = familyForm h k z := rfl

theorem familyFormEquiv_symm (k : ℕ) (b : Along I σ G k) (hb : FiberForm.SmoothOn b) :
    familyForm h k ((familyFormEquiv h G k).symm ⟨b, hb⟩) = b :=
  congrArg Subtype.val ((familyFormEquiv h G k).apply_symm_apply ⟨b, hb⟩)

end GlobalResolutions.Kernel.CE
