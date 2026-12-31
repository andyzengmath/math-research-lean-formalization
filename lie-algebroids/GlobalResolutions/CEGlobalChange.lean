module

public import GlobalResolutions.CEGlobal
public import GlobalResolutions.CEPostcomposition

@[expose] public section

/-!
# Change of parameters and simplex operators on the split map in charts
-/

open Bundle Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M] {J : ModelWithCorners ℝ D K}
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {p : ℕ} {σ : M → ↥(ordered p) → N}
    {E : ℕ → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (E i)]
    {h : ChartJoint J I σ}

variable (v : Values E (globalFunctions h))

theorem globalMap_pullback {q : ℕ} (τ : SimplexMap p q) :
    globalMap (v.along (ManifoldScalar.pullback τ J M) (globalFunctions_pullback h τ)) =
      (ManifoldScalar.pullback τ J M).comp (globalMap v) :=
  v.extend_along _ _ (ManifoldScalar.gradedComm J M p) (ManifoldScalar.gradedComm J M q)

theorem globalMap_pullback_commutes {q : ℕ} (τ : SimplexMap p q)
    {Q : Differential (grading C^∞⟮I, N; ℝ⟯ E)}
    (hd : (globalMap v).Commutes Q (ManifoldScalar.dg J M p)) :
    (globalMap (v.along (ManifoldScalar.pullback τ J M) (globalFunctions_pullback h τ))).Commutes
      Q (ManifoldScalar.dg J M q) :=
  v.commutes_along _ _ (ManifoldScalar.gradedComm J M p) (ManifoldScalar.gradedComm J M q)
    hd (ManifoldScalar.pullback_commutes τ J M)

variable {Y L R : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace L] [TopologicalSpace R] [ChartedSpace L R]
    {J' : ModelWithCorners ℝ Y L} {g : R → M} (hg : ManifoldParameter J' J g)

theorem globalMap_change :
    globalMap (v.along (ManifoldScalar.change hg p) (globalFunctions_change h hg)) =
      (ManifoldScalar.change hg p).comp (globalMap v) :=
  v.extend_along _ _ (ManifoldScalar.gradedComm J M p) (ManifoldScalar.gradedComm J' R p)

theorem globalMap_change_commutes {Q : Differential (grading C^∞⟮I, N; ℝ⟯ E)}
    (hd : (globalMap v).Commutes Q (ManifoldScalar.dg J M p)) :
    (globalMap (v.along (ManifoldScalar.change hg p) (globalFunctions_change h hg))).Commutes
      Q (ManifoldScalar.dg J' R p) :=
  v.commutes_along _ _ (ManifoldScalar.gradedComm J M p) (ManifoldScalar.gradedComm J' R p)
    hd (ManifoldScalar.change_commutes hg p)

end GlobalResolutions.Kernel.CE
