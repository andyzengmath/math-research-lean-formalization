module

public import GlobalResolutions.CEFamily
public import GlobalResolutions.CEGlobal
public import GlobalResolutions.CEPostcomposition
public import GlobalResolutions.MCOpenPullback

@[expose] public section

/-!
# Equivalence of the two differential tests on an open parameter set
-/

open Bundle Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {U : TopologicalSpace.Opens D} {p : ℕ}
    {σ : U → ↥(ordered p) → N} {h : Joint I σ}
    {E : ℕ → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (E i)]
    (v : Values E (functions h))

theorem open_comparison :
    globalMap (v.along (asManifold U p) (asManifold_functions h).symm) =
      (asManifold U p).comp (familyMap v) :=
  v.extend_along _ _ (ScalarFamily.gradedComm (U : Set D) p)
    (ManifoldScalar.gradedComm 𝓘(ℝ, D) U p)

theorem open_commutes_iff (Q : Differential (grading C^∞⟮I, N; ℝ⟯ E)) :
    (globalMap (v.along (asManifold U p) (asManifold_functions h).symm)).Commutes
        Q (ManifoldScalar.dg 𝓘(ℝ, D) U p) ↔
      (familyMap v).Commutes Q (ScalarFamily.dg (U : Set D) p) := by
  rw [open_comparison]
  constructor
  · intro hyp z
    apply (asManifold_bijective U p).injective
    exact (hyp z).trans (asManifold_commutes U p _).symm
  · intro hyp z
    exact (congrArg (asManifold U p).hom (hyp z)).trans (asManifold_commutes U p _)

end GlobalResolutions.Kernel.CE
