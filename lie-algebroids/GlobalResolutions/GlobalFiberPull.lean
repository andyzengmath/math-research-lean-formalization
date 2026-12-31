module

public import GlobalResolutions.GlobalFiber
public import GlobalResolutions.FiberReindex
public import GlobalResolutions.CEComponentMap
public import GlobalResolutions.CEGlobalChange

@[expose] public section

/-!
# Pullback of relative tensor forms in parameter charts

The tensor description of a smooth field commutes with simplex operators
and smooth changes of the parameter manifold, including at corners.
-/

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
    {I : ModelWithCorners ℝ F H} {p q : ℕ} {σ : M → ↥(ordered p) → N}
    (h : ChartJoint J I σ) (k : ℕ)
    {G : Type*} [AddCommGroup G] [Module C^∞⟮I, N; ℝ⟯ G]

def globalPullback (τ : SimplexMap p q) (z : G ⊗[C^∞⟮I, N; ℝ⟯] globalPart h k) :
    G ⊗[C^∞⟮I, N; ℝ⟯] globalPart (h.simplex τ) k :=
  TensorProduct.map LinearMap.id (componentMap (ManifoldScalar.pullback τ J M)
    (globalFunctions_pullback h τ) (ManifoldScalar.gradedComm J M p)
    (ManifoldScalar.gradedComm J M q) k) z

theorem globalForm_pullback (τ : SimplexMap p q) (z : G ⊗[C^∞⟮I, N; ℝ⟯] globalPart h k) :
    globalForm (h.simplex τ) k (globalPullback h k τ z) =
      FiberForm.pull id (fun s : ordered q => ⟨τ.map s, τ.mapsTo_ordered s.property⟩)
        τ.linear.toLinearMap (globalForm h k z) :=
  FiberForm.evaluate_pull (fun x t => fiberPoint I (σ x t))
    (globalRead h k) (globalRead_smul h k) id
    (fun s : ordered q => ⟨τ.map s, τ.mapsTo_ordered s.property⟩) τ.linear.toLinearMap
    (componentMap (ManifoldScalar.pullback τ J M) (globalFunctions_pullback h τ)
      (ManifoldScalar.gradedComm J M p) (ManifoldScalar.gradedComm J M q) k)
    (globalRead (h.simplex τ) k) (globalRead_smul (h.simplex τ) k)
    (fun m x t v => ManifoldScalar.value_pullback τ x k t v m.val) z

variable {Y L R : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace L] [TopologicalSpace R] [ChartedSpace L R]
    {J' : ModelWithCorners ℝ Y L} {g : R → M} (hg : ManifoldParameter J' J g)

def globalChange (z : G ⊗[C^∞⟮I, N; ℝ⟯] globalPart h k) :
    G ⊗[C^∞⟮I, N; ℝ⟯] globalPart (h.change hg) k :=
  TensorProduct.map LinearMap.id (componentMap (ManifoldScalar.change hg p)
    (globalFunctions_change h hg) (ManifoldScalar.gradedComm J M p)
    (ManifoldScalar.gradedComm J' R p) k) z

theorem globalForm_change (z : G ⊗[C^∞⟮I, N; ℝ⟯] globalPart h k) :
    globalForm (h.change hg) k (globalChange h k hg z) =
      FiberForm.pull g id LinearMap.id (globalForm h k z) :=
  FiberForm.evaluate_pull (fun x t => fiberPoint I (σ x t))
    (globalRead h k) (globalRead_smul h k) g id LinearMap.id
    (componentMap (ManifoldScalar.change hg p) (globalFunctions_change h hg)
      (ManifoldScalar.gradedComm J M p) (ManifoldScalar.gradedComm J' R p) k)
    (globalRead (h.change hg) k) (globalRead_smul (h.change hg) k)
    (fun m y t v => ManifoldScalar.value_change hg y k t v m.val) z

variable [Module.Finite C^∞⟮I, N; ℝ⟯ G] [Module.Projective C^∞⟮I, N; ℝ⟯ G]

theorem globalFormEquiv_symm_pullback_iff (τ : SimplexMap p q)
    (b : {b : Along I σ G k // FiberForm.SmoothIn J b})
    (c : {c : Along I (fun x (s : ordered q) => σ x ⟨τ.map s, τ.mapsTo_ordered s.property⟩)
      G k // FiberForm.SmoothIn J c}) :
    globalPullback h k τ ((globalFormEquiv h G k).symm b) =
        (globalFormEquiv (h.simplex τ) G k).symm c ↔
      FiberForm.pull id (fun s : ordered q => ⟨τ.map s, τ.mapsTo_ordered s.property⟩)
        τ.linear.toLinearMap b.val = c.val := by
  rw [Equiv.eq_symm_apply, ← Subtype.val_inj, globalFormEquiv_apply, globalForm_pullback,
    globalFormEquiv_symm h k b.val b.property]

theorem globalFormEquiv_symm_change_iff (b : {b : Along I σ G k // FiberForm.SmoothIn J b})
    (c : {c : Along I (σ ∘ g) G k // FiberForm.SmoothIn J' c}) :
    globalChange h k hg ((globalFormEquiv h G k).symm b) =
        (globalFormEquiv (h.change hg) G k).symm c ↔
      FiberForm.pull g id LinearMap.id b.val = c.val := by
  rw [Equiv.eq_symm_apply, ← Subtype.val_inj, globalFormEquiv_apply, globalForm_change,
    globalFormEquiv_symm h k b.val b.property]

end GlobalResolutions.Kernel.CE
