module

public import GlobalResolutions.CEFamily
public import GlobalResolutions.CEPostcomposition

@[expose] public section

/-!
# Change of parameters and simplex operators on the split family map
-/

open Bundle Set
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
    {E : ℕ → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (E i)]
    {h : Joint I σ}

variable (v : Values E (functions h))

theorem familyMap_pullback {q : ℕ} (τ : SimplexMap p q) :
    familyMap (v.along (ScalarFamily.pullback τ P) (functions_pullback h τ)) =
      (ScalarFamily.pullback τ P).comp (familyMap v) :=
  v.extend_along _ _ (ScalarFamily.gradedComm P p) (ScalarFamily.gradedComm P q)

theorem familyMap_pullback_commutes {q : ℕ} (τ : SimplexMap p q)
    {D : Differential (grading C^∞⟮I, N; ℝ⟯ E)}
    (hd : (familyMap v).Commutes D (ScalarFamily.dg P p)) :
    (familyMap (v.along (ScalarFamily.pullback τ P) (functions_pullback h τ))).Commutes
      D (ScalarFamily.dg P q) :=
  v.commutes_along _ _ (ScalarFamily.gradedComm P p) (ScalarFamily.gradedComm P q)
    hd (ScalarFamily.pullback_commutes τ P)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {R : Set Y}
    {g : Y → X} (hg : SmoothParameter g R P)

theorem familyMap_change :
    familyMap (v.along (ScalarFamily.change hg p) (functions_change h hg)) =
      (ScalarFamily.change hg p).comp (familyMap v) :=
  v.extend_along _ _ (ScalarFamily.gradedComm P p) (ScalarFamily.gradedComm R p)

theorem familyMap_change_commutes {D : Differential (grading C^∞⟮I, N; ℝ⟯ E)}
    (hd : (familyMap v).Commutes D (ScalarFamily.dg P p)) :
    (familyMap (v.along (ScalarFamily.change hg p) (functions_change h hg))).Commutes
      D (ScalarFamily.dg R p) :=
  v.commutes_along _ _ (ScalarFamily.gradedComm P p) (ScalarFamily.gradedComm R p)
    hd (ScalarFamily.change_commutes hg p)

end GlobalResolutions.Kernel.CE
