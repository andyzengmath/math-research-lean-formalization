module

public import GlobalResolutions.FamilyFields
public import GlobalResolutions.CEFamilyTensor

@[expose] public section

/-!
# The anchor and positive tests on parameter sets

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

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {P : Set X} {p : ℕ} {σ : P → ↥(ordered p) → N}
    (h : Joint I σ)
    (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Finite C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Projective C^∞⟮I, N; ℝ⟯ (G i)]

theorem familyForm_first (s : Tensors G (functions h) (ScalarFamily.gradedComm P p))
    (x : P) (t : ordered p) (u : Times p) :
    familyForm h 1 (s 0) x t (fun _ => u) =
      familyOne h (G := G) (V := fun y => Fiber (fiberPoint I y) (G 0))
        (fun y => Fiber.sectionValue (fiberPoint I y))
        (fun y => Fiber.sectionValue_smul (fiberPoint I y)) s x t u := by
  apply Fiber.ext
  intro l
  have he := familyOne_pair h (G := G) (V := fun y => Fiber (fiberPoint I y) (G 0))
    (fun y => Fiber.sectionValue (fiberPoint I y))
    (fun y => Fiber.sectionValue_smul (fiberPoint I y)) s l x t
    (Fiber.test (fiberPoint I (σ x t)) l)
    (fun g => (Fiber.test_sectionValue (fiberPoint I (σ x t)) l g).symm) u
  refine (familyForm_contract h 1 (s 0) l x t (fun _ => u)).trans ?_
  rw [ScalarFamily.value_one]
  rw [tensorValues_apply, xi_zero] at he
  exact he

variable (b : FamilyFields I σ G) [FiniteDimensional ℝ F] [T2Space N] [IsManifold I ∞ N]

theorem familyFormMap_commutes_iff
    (ρ : ∀ y, Fiber (fiberPoint I y) (G 0) →ₗ[ℝ] TangentSpace I y)
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)))
    (hQ : ∀ a g y, functionPart Q a g y =
      anchorFunction ρ a y (Fiber.sectionValue (fiberPoint I y) g)) :
    (familyFormMap h G b).Commutes Q (ScalarFamily.dg P p) ↔
      (∀ x t u, velocity I (σ x) t u = ρ (σ x t) ((b 0).val x t (fun _ => u))) ∧
      ∀ i l, (familyFormMap h G b).hom
        (Q.toLinearMap (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l)) =
        ScalarFamily.d P p ((familyFormMap h G b).hom
          (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l)) := by
  let s := (familyFieldsEquiv h G).symm b
  let e := fun (y : N) => Fiber.sectionValue (fiberPoint I y) (G := G 0)
  let v := tensorValues G (functions h) (ScalarFamily.gradedComm P p) s
  refine (familyTensor_commutes_iff h (G := G) e
    (fun y => Fiber.sectionValue_smul (fiberPoint I y)) s ρ Q hQ).trans ?_
  apply and_congr
  · rw [anchorEquation_iff]
    have eq : familyForm h 1 (s 0) = (b 0).val := familyFieldsEquiv_symm h G b 0
    rw [← eq]
    exact forall_congr' fun x => forall_congr' fun t => forall_congr' fun u => by
      rw [familyForm_first h G s]
  · refine forall_congr' fun i => forall_congr' fun l => ?_
    have hv : (familyFormMap h G b).hom
        (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l) = v.value i l :=
      v.extend_symbol (ScalarFamily.gradedComm P p) i l
    rw [hv]
    exact Iff.rfl

end GlobalResolutions.Kernel.CE
