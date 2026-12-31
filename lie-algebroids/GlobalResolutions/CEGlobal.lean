module

public import GlobalResolutions.CEFunctionPart
public import GlobalResolutions.MCGlobalAnchored

@[expose] public section

/-!
# Extension into smooth relative forms in parameter charts

Local smoothness in the chosen charts suffices for the full extension
test with global relative forms. The test does not choose a model
fiber for the degree-one source.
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

variable {h : ChartJoint J I σ}

def globalMap (v : Values E (globalFunctions h)) :
    ScalarMap (grading C^∞⟮I, N; ℝ⟯ E) (ManifoldScalar.ringGrade J M p) :=
  v.extend (ManifoldScalar.gradedComm J M p)

theorem globalMap_point (v : Values E (globalFunctions h)) (f : C^∞⟮I, N; ℝ⟯)
    (x : M) (t : ordered p) :
    (ManifoldScalar.point J x t).hom ((globalMap v).hom
      (algebraMap C^∞⟮I, N; ℝ⟯ (Split C^∞⟮I, N; ℝ⟯ E) f)) = f (σ x t) := by
  rw [globalMap, Values.extend_coeff, point_globalFunctions]

variable [FiniteDimensional ℝ F] [T2Space N] [IsManifold I ∞ N]
    {V : N → Type*} [∀ y, AddCommMonoid (V y)] [∀ y, Module ℝ (V y)]
    {ρ : ∀ y, V y →ₗ[ℝ] TangentSpace I y}
    {α : ∀ x t, Times p →ₗ[ℝ] V (σ x t)}

theorem globalMap_commutes_iff (v : Values E (globalFunctions h))
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ E))
    (hQ : ∀ f x t u, ManifoldScalar.oneValue J x t u (v.value 0 (functionPart Q f)) =
      anchorFunction ρ f (σ x t) (α x t u)) :
    (globalMap v).Commutes Q (ManifoldScalar.dg J M p) ↔
      AnchorEquation σ ρ α ∧
      ∀ i l, (globalMap v).hom (Q.toLinearMap (symbol C^∞⟮I, N; ℝ⟯ E i l)) =
        ManifoldScalar.d J M p (v.value i l) := by
  rw [globalMap, v.commutes_iff_functionPart]
  refine and_congr_left' ?_
  rw [← d_globalFunctions_pointwise h ρ α]
  constructor
  · intro hf f x t u
    exact (congrArg (ManifoldScalar.oneValue J x t u) (hf f)).trans (hQ f x t u)
  · intro hf f
    have hz := (globalFunctions h).preserves (RingGrade.base_zero _ f)
    exact ManifoldScalar.ext_one ((ManifoldScalar.dg J M p).degree hz)
      (v.degree_mem 0 _) fun x t u => (hf f x t u).trans (hQ f x t u).symm

end GlobalResolutions.Kernel.CE
