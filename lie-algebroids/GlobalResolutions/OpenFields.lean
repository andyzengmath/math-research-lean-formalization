module

public import GlobalResolutions.FamilyFieldsPull
public import GlobalResolutions.GlobalFieldsPull
public import GlobalResolutions.FiberOpen

@[expose] public section

/-!
# Agreement of the two split tests on Euclidean opens

The same alternating fields define the map in the two parameter
models. The coefficient identification intertwines the maps and
reflects their differential equations.
-/

open TopologicalSpace
open Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped TensorProduct ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {U : Opens D} {p : ℕ}
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {σ : U → ↥(ordered p) → N}
    (h : Joint (P := (U : Set D)) I σ)
    (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)]

def openFields :
    FamilyFields (P := (U : Set D)) I σ G ≃ GlobalFields 𝓘(ℝ, D) I σ G where
  toFun b i := ⟨(b i).val, (FiberForm.smoothOn_iff_smoothIn _).mp (b i).property⟩
  invFun b i := ⟨(b i).val, (FiberForm.smoothOn_iff_smoothIn _).mpr (b i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [∀ i, Module.Finite C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Projective C^∞⟮I, N; ℝ⟯ (G i)]
    (b : FamilyFields (P := (U : Set D)) I σ G)

theorem openFields_tensor :
    changeTensor G (asManifold U p) (asManifold_functions h).symm
        (ScalarFamily.gradedComm (U : Set D) p) (ManifoldScalar.gradedComm 𝓘(ℝ, D) U p)
        ((familyFieldsEquiv h G).symm b) =
      (globalFieldsEquiv h.asManifold G).symm (openFields G b) := by
  rw [Equiv.eq_symm_apply]
  funext i
  apply Subtype.ext
  rw [globalFieldsEquiv_apply]
  exact (globalForm_asManifold h (i + 1) ((familyFieldsEquiv h G).symm b i)).trans
    (familyFieldsEquiv_symm h G b i)

theorem openFields_formMap :
    globalFormMap h.asManifold G (openFields G b) =
      (asManifold U p).comp (familyFormMap h G b) := by
  rw [globalFormMap, ← openFields_tensor, tensorMap_change]
  rfl

theorem openFields_commutes_iff
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G))) :
    (globalFormMap h.asManifold G (openFields G b)).Commutes Q (ManifoldScalar.dg 𝓘(ℝ, D) U p) ↔
      (familyFormMap h G b).Commutes Q (ScalarFamily.dg (U : Set D) p) := by
  rw [openFields_formMap]
  let v := tensorValues G (functions h) (ScalarFamily.gradedComm (U : Set D) p)
    ((familyFieldsEquiv h G).symm b)
  have eq := open_commutes_iff (U := U) v Q
  rw [open_comparison] at eq
  exact eq

end GlobalResolutions.Kernel.CE
