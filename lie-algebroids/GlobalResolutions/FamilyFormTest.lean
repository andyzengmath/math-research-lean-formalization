module

public import GlobalResolutions.CEFormTest
public import GlobalResolutions.FamilyFieldsPull
public import GlobalResolutions.FamilyFormAnchor

@[expose] public section

/-!
# Differential compatibility of smooth fields on parameter sets

The relative differential acts slice by slice. The anchor and the
positive tests below the top degree detect compatibility, which
persists under simplex and parameter changes.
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
    (b : FamilyFields I σ G)
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)))

private theorem family_top (d : ℤ) (hd : (p : ℤ) < d) :
    ∀ z ∈ (ScalarFamily.ringGrade P p).grade.part d, z = 0 := by
  intro z hz
  apply ScalarFamily.ext
  intro x
  have h := hz x
  rw [map_zero]
  rwa [ScalarSlice.part_outside _ p (Or.inr hd), Submodule.mem_bot] at h

theorem familyFormMap_commutes_below [FiniteDimensional ℝ F] [T2Space N] [IsManifold I ∞ N]
    (ρ : ∀ y, Fiber (fiberPoint I y) (G 0) →ₗ[ℝ] TangentSpace I y)
    (hQ : ∀ a g y, functionPart Q a g y =
      anchorFunction ρ a y (Fiber.sectionValue (fiberPoint I y) g)) :
    (familyFormMap h G b).Commutes Q (ScalarFamily.dg P p) ↔
      (∀ x t u, velocity I (σ x) t u = ρ (σ x t) ((b 0).val x t (fun _ => u))) ∧
      ∀ i, i + 1 < p → ∀ l, (familyFormMap h G b).hom
        (Q.toLinearMap (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l)) =
        ScalarFamily.d P p ((familyFormMap h G b).hom
          (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l)) :=
  (familyFormMap_commutes_iff h G b ρ Q hQ).trans
    (and_congr Iff.rfl (symbol_tests_iff_below _ Q (ScalarFamily.dg P p) family_top))

theorem familyFormMap_commutes_zero (hp : p = 0) :
    (familyFormMap h G b).Commutes Q (ScalarFamily.dg P p) := by
  rw [commutes_iff_below _ _ _ family_top]
  exact ⟨fun h => by omega, fun _ h => by omega⟩

theorem familyFormMap_commutes_iff_slice :
    (familyFormMap h G b).Commutes Q (ScalarFamily.dg P p) ↔
      ∀ x : P, ((ScalarFamily.slice x p).comp (familyFormMap h G b)).Commutes Q
        (ScalarSlice.dg x.val p) := by
  constructor
  · intro hc x z
    exact congrArg (ScalarFamily.slice x p).hom (hc z)
  · intro hc z
    exact ScalarFamily.ext fun x => hc x z

variable {Q}

theorem familyFormMap_commutes_pullback {q : ℕ} (τ : SimplexMap p q)
    (hc : (familyFormMap h G b).Commutes Q (ScalarFamily.dg P p)) :
    (familyFormMap (h.simplex τ) G (familyFieldsPullback G b τ)).Commutes Q
      (ScalarFamily.dg P q) := by
  rw [familyFormMap_pullback]
  intro z
  exact (congrArg (ScalarFamily.pullback τ P).hom (hc z)).trans
    (ScalarFamily.pullback_commutes τ P _)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {R : Set Y}
    {g : Y → X} (hg : SmoothParameter g R P)

theorem familyFormMap_commutes_change
    (hc : (familyFormMap h G b).Commutes Q (ScalarFamily.dg P p)) :
    (familyFormMap (h.change hg) G (familyFieldsChange G b hg)).Commutes Q
      (ScalarFamily.dg R p) := by
  rw [familyFormMap_change]
  intro z
  exact (congrArg (ScalarFamily.change hg p).hom (hc z)).trans
    (ScalarFamily.change_commutes hg p _)

end GlobalResolutions.Kernel.CE
