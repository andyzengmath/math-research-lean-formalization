module

public import GlobalResolutions.FamilyFields
public import GlobalResolutions.FamilyFiberPull
public import GlobalResolutions.FiberPullSmooth
public import GlobalResolutions.CETensorChange

@[expose] public section

/-!
# Substitution on positive fields on parameter sets

The pullback of the fields on each tuple of directions realizes
postcomposition on the entire split CE algebra.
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
    (b : FamilyFields I σ G)

def familyFieldsPullback {q : ℕ} (τ : SimplexMap p q) :
    FamilyFields I (fun x (s : ordered q) => σ x ⟨τ.map s, τ.mapsTo_ordered s.property⟩) G :=
  fun i => ⟨FiberForm.pull id
    (fun s : ordered q => (⟨τ.map s, τ.mapsTo_ordered s.property⟩ : ordered p))
    τ.linear.toLinearMap (b i).val, (b i).property.simplex τ⟩

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {R : Set Y}
    {g : Y → X} (hg : SmoothParameter g R P)

def familyFieldsChange : FamilyFields I (fun y : R => σ ⟨g y, hg.maps y.property⟩) G :=
  fun i => ⟨FiberForm.pull (fun y : R => ⟨g y, hg.maps y.property⟩) id LinearMap.id
    (b i).val, (b i).property.change hg⟩

variable [∀ i, Module.Finite C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Projective C^∞⟮I, N; ℝ⟯ (G i)]

theorem familyFieldsEquiv_pullback {q : ℕ} (τ : SimplexMap p q) :
    changeTensor G (ScalarFamily.pullback τ P) (functions_pullback h τ)
        (ScalarFamily.gradedComm P p) (ScalarFamily.gradedComm P q)
        ((familyFieldsEquiv h G).symm b) =
      (familyFieldsEquiv (h.simplex τ) G).symm (familyFieldsPullback G b τ) := by
  funext i
  exact (familyFormEquiv_symm_pullback_iff h (i + 1) τ (b i)
    (familyFieldsPullback G b τ i)).mpr rfl

theorem familyFormMap_pullback {q : ℕ} (τ : SimplexMap p q) :
    familyFormMap (h.simplex τ) G (familyFieldsPullback G b τ) =
      (ScalarFamily.pullback τ P).comp (familyFormMap h G b) := by
  rw [familyFormMap, ← familyFieldsEquiv_pullback, tensorMap_change]
  rfl

theorem familyFieldsEquiv_change :
    changeTensor G (ScalarFamily.change hg p) (functions_change h hg)
        (ScalarFamily.gradedComm P p) (ScalarFamily.gradedComm R p)
        ((familyFieldsEquiv h G).symm b) =
      (familyFieldsEquiv (h.change hg) G).symm (familyFieldsChange G b hg) := by
  funext i
  exact (familyFormEquiv_symm_change_iff h (i + 1) hg (b i)
    (familyFieldsChange G b hg i)).mpr rfl

theorem familyFormMap_change :
    familyFormMap (h.change hg) G (familyFieldsChange G b hg) =
      (ScalarFamily.change hg p).comp (familyFormMap h G b) := by
  rw [familyFormMap, ← familyFieldsEquiv_change, tensorMap_change]
  rfl

end GlobalResolutions.Kernel.CE
