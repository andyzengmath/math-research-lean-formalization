module

public import GlobalResolutions.GlobalFormPart
public import GlobalResolutions.FiberEquivalence

@[expose] public section

/-!
# Relative forms with values in the point fibers in parameter charts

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

variable {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M] {J : ModelWithCorners ℝ D K}
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {p : ℕ} {σ : M → ↥(ordered p) → N}
    (h : ChartJoint J I σ)
    {G : Type*} [AddCommGroup G] [Module C^∞⟮I, N; ℝ⟯ G]

def globalForm (k : ℕ) (z : G ⊗[C^∞⟮I, N; ℝ⟯] globalPart h k) : Along I σ G k :=
  FiberForm.evaluate (fun x t => fiberPoint I (σ x t)) (globalRead h k) (globalRead_smul h k) z

theorem globalForm_tmul (k : ℕ) (g : G) (m : globalPart h k) (x : M)
    (t : ordered p) (v : Fin k → Times p) :
    globalForm h k (g ⊗ₜ[C^∞⟮I, N; ℝ⟯] m) x t v =
      ManifoldScalar.value J x k t v m.val • Fiber.sectionValue (fiberPoint I (σ x t)) g :=
  FiberForm.evaluate_tmul _ _ _ _ _ _ _ _

include h in
theorem globalForm_range (k : ℕ) (b : Along I σ G k) :
    (∀ l, ∃ m, ∀ x t v, globalRead h k x t m v = FiberForm.contract b l x t v) ↔
      FiberForm.SmoothIn J b :=
  forall_congr' fun l => globalRead_iff h k (FiberForm.contract b l)

variable [Module.Finite C^∞⟮I, N; ℝ⟯ G] [Module.Projective C^∞⟮I, N; ℝ⟯ G]

theorem globalForm_contract (k : ℕ) (z : G ⊗[C^∞⟮I, N; ℝ⟯] globalPart h k)
    (l : G →ₗ[C^∞⟮I, N; ℝ⟯] C^∞⟮I, N; ℝ⟯) (x : M) (t : ordered p) (v : Fin k → Times p) :
    FiberForm.contract (globalForm h k z) l x t v =
      ManifoldScalar.value J x k t v (tensorPair _ _ _ z l).val :=
  FiberForm.contract_evaluate _ _ _ _ _ _ _ _

theorem globalForm_existsUnique_iff (k : ℕ) (b : Along I σ G k) :
    (∃! z, globalForm h k z = b) ↔ FiberForm.SmoothIn J b :=
  (FiberForm.existsUnique_iff _ _ (globalRead_smul h k) (globalRead_ext h k) b).trans
    (globalForm_range h k b)

variable (G) in
def globalFormEquiv (k : ℕ) :
    G ⊗[C^∞⟮I, N; ℝ⟯] globalPart h k ≃ { b : Along I σ G k // FiberForm.SmoothIn J b } :=
  FiberForm.evaluateEquiv _ _ (globalRead_smul h k) (globalRead_ext h k) (globalForm_range h k)

theorem globalFormEquiv_apply (k : ℕ) (z : G ⊗[C^∞⟮I, N; ℝ⟯] globalPart h k) :
    (globalFormEquiv h G k z).val = globalForm h k z := rfl

theorem globalFormEquiv_symm (k : ℕ) (b : Along I σ G k) (hb : FiberForm.SmoothIn J b) :
    globalForm h k ((globalFormEquiv h G k).symm ⟨b, hb⟩) = b :=
  congrArg Subtype.val ((globalFormEquiv h G k).apply_symm_apply ⟨b, hb⟩)

end GlobalResolutions.Kernel.CE
