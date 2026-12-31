module

public import GlobalResolutions.CEOpenChange
public import GlobalResolutions.CEComponentMap
public import GlobalResolutions.FiberReindex
public import GlobalResolutions.FamilyFiber
public import GlobalResolutions.GlobalFiber

@[expose] public section

/-!
# Agreement of the fiber forms on Euclidean test opens

Passing to the inherited manifold charts preserves the scalar values
and the alternating field in each tensor degree.
-/

open TopologicalSpace
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped TensorProduct ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {U : Opens D} {p k : ℕ}
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {σ : U → ↥(ordered p) → N}

namespace Bar.MCFunctions

theorem Joint.asManifold (h : Joint (P := (U : Set D)) I σ) :
    ChartJoint 𝓘(ℝ, D) I σ :=
  (chartJoint_open_iff U I σ).mpr h

theorem value_asManifold (x : U) (k : ℕ) (t : ordered p) (v : Fin k → Times p)
    (a : ScalarFamily.Space (U : Set D) p) :
    ManifoldScalar.value 𝓘(ℝ, D) x k t v ((asManifold U p).hom a) =
      ScalarFamily.value (P := (U : Set D)) x k t v a :=
  ScalarSlice.value_relabel x k t v (ScalarFamily.atParam (P := (U : Set D)) x p a)

end Bar.MCFunctions

namespace CE

theorem FiberForm.smoothOn_iff_smoothIn {A G : Type*} [CommRing A] [AddCommGroup G]
    [Module A G] {χ : U → ↥(ordered p) → A →+* ℝ} (b : FiberForm χ G (Times p) k) :
    FiberForm.SmoothOn (P := (U : Set D)) b ↔ FiberForm.SmoothIn 𝓘(ℝ, D) b :=
  forall_congr' fun _ => exists_congr fun f =>
    and_congr (chartJoint_open_iff U 𝓘(ℝ, Times p [⋀^Fin k]→L[ℝ] ℝ) f).symm Iff.rfl

variable (h : Joint (P := (U : Set D)) I σ)

theorem globalRead_asManifold (k : ℕ) (x : U) (t : ordered p) (m : familyPart h k)
    (v : Fin k → Times p) :
    globalRead h.asManifold k x t
      (componentMap (asManifold U p) (asManifold_functions h).symm
        (ScalarFamily.gradedComm (U : Set D) p) (ManifoldScalar.gradedComm 𝓘(ℝ, D) U p) k m) v =
      familyRead h k x t m v :=
  value_asManifold x k t v m.val

theorem globalForm_asManifold {G : Type*} [AddCommGroup G] [Module C^∞⟮I, N; ℝ⟯ G] (k : ℕ)
    (z : G ⊗[C^∞⟮I, N; ℝ⟯] familyPart h k) :
    globalForm h.asManifold k
      (TensorProduct.map LinearMap.id
        (componentMap (asManifold U p) (asManifold_functions h).symm
          (ScalarFamily.gradedComm (U : Set D) p) (ManifoldScalar.gradedComm 𝓘(ℝ, D) U p) k) z) =
      familyForm h k z := by
  rw [← FiberForm.pull_id (familyForm h k z)]
  exact FiberForm.evaluate_pull _ _ (familyRead_smul h k) id id LinearMap.id _
    _ (globalRead_smul h.asManifold k) (fun m x t v => globalRead_asManifold h k x t m v) z

end CE

end GlobalResolutions.Kernel
