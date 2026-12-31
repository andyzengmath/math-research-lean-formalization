module

public import GlobalResolutions.FamilyAnchorSections

@[expose] public section

/-!
# Differential tests for the positive fields

Only outputs of degree at most the simplex dimension can be nonzero.
The coefficient test can also be read as the anchor equation when
the source differential has the stated function component.
-/

open Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold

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
    (b : FamilyFields I σ G)
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)))

def FamilyEquations : Prop :=
  (0 < p → ∀ a, (familyFormMap h G b).hom
    (Q.toLinearMap (algebraMap C^∞⟮I, N; ℝ⟯ (Split C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)) a)) =
      ScalarFamily.d P p ((functions h).hom a)) ∧
  ∀ i, i + 1 < p → ∀ l, (familyFormMap h G b).hom
      (Q.toLinearMap (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l)) =
      ScalarFamily.d P p ((familyFormMap h G b).hom
        (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l))

theorem equations_iff_commutes :
    FamilyEquations h G b Q ↔ (familyFormMap h G b).Commutes Q (ScalarFamily.dg P p) := by
  have top (d : ℤ) (hd : (p : ℤ) < d) :
      ∀ z ∈ (ScalarFamily.ringGrade P p).grade.part d, z = 0 := by
    intro z hz
    change z ∈ ScalarFamily.part P p d at hz
    rwa [ScalarFamily.part_outside P p (Or.inr hd), Submodule.mem_bot] at hz
  rw [commutes_iff_below _ _ _ top]
  simp only [FamilyEquations, familyFormMap_coeff]
  rfl

theorem equations_zero (hp : p = 0) : FamilyEquations h G b Q :=
  (equations_iff_commutes h G b Q).mpr (familyFormMap_commutes_zero h G b Q hp)

theorem equations_iff_anchor [FiniteDimensional ℝ F] [T2Space N] [IsManifold I ∞ N]
    (ρ : G 0 →ₗ[C^∞⟮I, N; ℝ⟯] Cₛ^∞⟮I; F, (TangentSpace I : N → Type _)⟯)
    (hQ : ∀ a g y, functionPart Q a g y = mfderiv I 𝓘(ℝ, ℝ) a y (ρ g y)) :
    FamilyEquations h G b Q ↔
      (∀ x t u, velocity I (σ x) t u =
        anchorOfSections ρ (σ x t) ((b 0).val x t (fun _ => u))) ∧
      ∀ i, i + 1 < p → ∀ l, (familyFormMap h G b).hom
          (Q.toLinearMap (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l)) =
          ScalarFamily.d P p ((familyFormMap h G b).hom
            (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l)) :=
  (equations_iff_commutes h G b Q).trans (familyFormMap_commutes_sections h G b ρ Q hQ)

end GlobalResolutions.Kernel.CE
