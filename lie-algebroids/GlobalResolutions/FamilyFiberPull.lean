module

public import GlobalResolutions.FamilyFiber
public import GlobalResolutions.FiberReindex
public import GlobalResolutions.CEComponentMap
public import GlobalResolutions.CEFamilyChange

@[expose] public section

/-!
# Pullback of relative tensor forms on parameter sets

Every simplex operator acts on the scalar factor and on each simplex
direction. A parameter change reindexes the form and preserves directions.
The inverse correspondence recovers the same pulled tensors.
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
    {I : ModelWithCorners ℝ F H} {P : Set X} {p q : ℕ} {σ : P → ↥(ordered p) → N}
    (h : Joint I σ) (k : ℕ)
    {G : Type*} [AddCommGroup G] [Module C^∞⟮I, N; ℝ⟯ G]

def familyPullback (τ : SimplexMap p q) (z : G ⊗[C^∞⟮I, N; ℝ⟯] familyPart h k) :
    G ⊗[C^∞⟮I, N; ℝ⟯] familyPart (h.simplex τ) k :=
  TensorProduct.map LinearMap.id (componentMap (ScalarFamily.pullback τ P)
    (functions_pullback h τ) (ScalarFamily.gradedComm P p) (ScalarFamily.gradedComm P q) k) z

theorem familyForm_pullback (τ : SimplexMap p q) (z : G ⊗[C^∞⟮I, N; ℝ⟯] familyPart h k) :
    familyForm (h.simplex τ) k (familyPullback h k τ z) =
      FiberForm.pull id (fun s : ordered q => ⟨τ.map s, τ.mapsTo_ordered s.property⟩)
        τ.linear.toLinearMap (familyForm h k z) :=
  FiberForm.evaluate_pull (fun x t => fiberPoint I (σ x t))
    (familyRead h k) (familyRead_smul h k) id
    (fun s : ordered q => ⟨τ.map s, τ.mapsTo_ordered s.property⟩) τ.linear.toLinearMap
    (componentMap (ScalarFamily.pullback τ P) (functions_pullback h τ)
      (ScalarFamily.gradedComm P p) (ScalarFamily.gradedComm P q) k)
    (familyRead (h.simplex τ) k) (familyRead_smul (h.simplex τ) k)
    (fun m x t v => ScalarFamily.value_pullback τ x k t v m.val) z

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {R : Set Y}
    {g : Y → X} (hg : SmoothParameter g R P)

def familyChange (z : G ⊗[C^∞⟮I, N; ℝ⟯] familyPart h k) :
    G ⊗[C^∞⟮I, N; ℝ⟯] familyPart (h.change hg) k :=
  TensorProduct.map LinearMap.id (componentMap (ScalarFamily.change hg p)
    (functions_change h hg) (ScalarFamily.gradedComm P p) (ScalarFamily.gradedComm R p) k) z

theorem familyForm_change (z : G ⊗[C^∞⟮I, N; ℝ⟯] familyPart h k) :
    familyForm (h.change hg) k (familyChange h k hg z) =
      FiberForm.pull (fun y : R => ⟨g y, hg.maps y.property⟩) id LinearMap.id
        (familyForm h k z) :=
  FiberForm.evaluate_pull (fun x t => fiberPoint I (σ x t))
    (familyRead h k) (familyRead_smul h k) (fun y : R => ⟨g y, hg.maps y.property⟩) id LinearMap.id
    (componentMap (ScalarFamily.change hg p) (functions_change h hg)
      (ScalarFamily.gradedComm P p) (ScalarFamily.gradedComm R p) k)
    (familyRead (h.change hg) k) (familyRead_smul (h.change hg) k)
    (fun m y t v => ScalarFamily.value_change hg y k t v m.val) z

variable [Module.Finite C^∞⟮I, N; ℝ⟯ G] [Module.Projective C^∞⟮I, N; ℝ⟯ G]

theorem familyFormEquiv_symm_pullback_iff (τ : SimplexMap p q)
    (b : {b : Along I σ G k // FiberForm.SmoothOn b})
    (c : {c : Along I (fun x (s : ordered q) => σ x ⟨τ.map s, τ.mapsTo_ordered s.property⟩)
      G k // FiberForm.SmoothOn c}) :
    familyPullback h k τ ((familyFormEquiv h G k).symm b) =
        (familyFormEquiv (h.simplex τ) G k).symm c ↔
      FiberForm.pull id (fun s : ordered q => ⟨τ.map s, τ.mapsTo_ordered s.property⟩)
        τ.linear.toLinearMap b.val = c.val := by
  rw [Equiv.eq_symm_apply, ← Subtype.val_inj, familyFormEquiv_apply, familyForm_pullback,
    familyFormEquiv_symm h k b.val b.property]

theorem familyFormEquiv_symm_change_iff (b : {b : Along I σ G k // FiberForm.SmoothOn b})
    (c : {c : Along I (fun y : R => σ ⟨g y, hg.maps y.property⟩) G k // FiberForm.SmoothOn c}) :
    familyChange h k hg ((familyFormEquiv h G k).symm b) =
        (familyFormEquiv (h.change hg) G k).symm c ↔
      FiberForm.pull (fun y : R => ⟨g y, hg.maps y.property⟩) id LinearMap.id b.val = c.val := by
  rw [Equiv.eq_symm_apply, ← Subtype.val_inj, familyFormEquiv_apply, familyForm_change,
    familyFormEquiv_symm h k b.val b.property]

end GlobalResolutions.Kernel.CE
