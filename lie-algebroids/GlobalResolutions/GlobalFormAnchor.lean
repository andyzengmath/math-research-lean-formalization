module

public import GlobalResolutions.GlobalFields
public import GlobalResolutions.CEGlobalTensor

@[expose] public section

/-!
# The anchor and positive tests in parameter charts

In degree one the tensor-field equivalence agrees with the pointwise
map of the anchor equation. This identifies the function part of
the differential test for the given split source differential.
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
    (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Finite C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Projective C^∞⟮I, N; ℝ⟯ (G i)]

theorem globalForm_first (s : Tensors G (globalFunctions h) (ManifoldScalar.gradedComm J M p))
    (x : M) (t : ordered p) (u : Times p) :
    globalForm h 1 (s 0) x t (fun _ => u) =
      globalOne h (G := G) (V := fun y => Fiber (fiberPoint I y) (G 0))
        (fun y => Fiber.sectionValue (fiberPoint I y))
        (fun y => Fiber.sectionValue_smul (fiberPoint I y)) s x t u := by
  apply Fiber.ext
  intro l
  have he := globalOne_pair h (G := G) (V := fun y => Fiber (fiberPoint I y) (G 0))
    (fun y => Fiber.sectionValue (fiberPoint I y))
    (fun y => Fiber.sectionValue_smul (fiberPoint I y)) s l x t
    (Fiber.test (fiberPoint I (σ x t)) l)
    (fun g => (Fiber.test_sectionValue (fiberPoint I (σ x t)) l g).symm) u
  refine (globalForm_contract h 1 (s 0) l x t (fun _ => u)).trans ?_
  rw [ManifoldScalar.value_one]
  rw [tensorValues_apply, xi_zero] at he
  exact he

variable (b : GlobalFields J I σ G) [FiniteDimensional ℝ F] [T2Space N] [IsManifold I ∞ N]

theorem globalFormMap_commutes_iff
    (ρ : ∀ y, Fiber (fiberPoint I y) (G 0) →ₗ[ℝ] TangentSpace I y)
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)))
    (hQ : ∀ a g y, functionPart Q a g y =
      anchorFunction ρ a y (Fiber.sectionValue (fiberPoint I y) g)) :
    (globalFormMap h G b).Commutes Q (ManifoldScalar.dg J M p) ↔
      (∀ x t u, velocity I (σ x) t u = ρ (σ x t) ((b 0).val x t (fun _ => u))) ∧
      ∀ i l, (globalFormMap h G b).hom
        (Q.toLinearMap (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l)) =
        ManifoldScalar.d J M p ((globalFormMap h G b).hom
          (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l)) := by
  let s := (globalFieldsEquiv h G).symm b
  let e := fun (y : N) => Fiber.sectionValue (fiberPoint I y) (G := G 0)
  let v := tensorValues G (globalFunctions h) (ManifoldScalar.gradedComm J M p) s
  refine (globalTensor_commutes_iff h (G := G) e
    (fun y => Fiber.sectionValue_smul (fiberPoint I y)) s ρ Q hQ).trans ?_
  apply and_congr
  · rw [anchorEquation_iff]
    have eq : globalForm h 1 (s 0) = (b 0).val := globalFieldsEquiv_symm h G b 0
    rw [← eq]
    exact forall_congr' fun x => forall_congr' fun t => forall_congr' fun u => by
      rw [globalForm_first h G s]
  · refine forall_congr' fun i => forall_congr' fun l => ?_
    have hv : (globalFormMap h G b).hom
        (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l) = v.value i l :=
      v.extend_symbol (ManifoldScalar.gradedComm J M p) i l
    rw [hv]
    exact Iff.rfl

end GlobalResolutions.Kernel.CE
