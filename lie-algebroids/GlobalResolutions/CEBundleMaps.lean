module

public import GlobalResolutions.CEDualSections
public import GlobalResolutions.CEFamily
public import GlobalResolutions.CEGlobal

@[expose] public section

/-!
# The differential test with bundle-valued degree-one data

The identification on sections gives the coefficient rule. Evaluation
of dual sections on the given degree-one datum is required independently
of all differential equations.
-/

open Bundle Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H}
    {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)]
    {V : N → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace (TotalSpace B V)] [∀ y, TopologicalSpace (V y)]
    [FiberBundle B V] [VectorBundle ℝ B V]

variable [IsManifold I ∞ N]
    {ρ : ∀ y, V y →ₗ[ℝ] TangentSpace I y}
    (hρ : ContMDiff (I.prod 𝓘(ℝ, B)) I.tangent ∞ (anchorBundleMap B ρ))
    (e : G 0 ≃ₗ[C^∞⟮I, N; ℝ⟯] Cₛ^∞⟮I; B, V⟯)
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)))

variable [FiniteDimensional ℝ F] [T2Space N] {p : ℕ}

section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Set X}
    {σ : P → ↥(ordered p) → N} {α : ∀ x t, Times p →ₗ[ℝ] V (σ x t)}

theorem familyMap_sections (hα : JointOne I B σ α)
    (v : Values (duals C^∞⟮I, N; ℝ⟯ G) (functions hα.base))
    (hQ : ∀ f s, functionPart Q f s = anchorDerivation hρ (e s) f)
    (hv : ∀ η, v.value 0 (sectionDual e η) = oneForms hα η) :
    (familyMap v).Commutes Q (ScalarFamily.dg P p) ↔
      AnchorEquation σ ρ α ∧
      ∀ i l, (familyMap v).hom
        (Q.toLinearMap (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l)) =
        ScalarFamily.d P p (v.value i l) := by
  apply familyMap_commutes_iff v Q
  intro f x t u
  rw [functionPart_eq_sectionDual hρ e Q f (hQ f), hv, oneValue_oneForms, qFunction_apply, anchorFunction_apply]

end

variable {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M] {J : ModelWithCorners ℝ D K}
    {σ : M → ↥(ordered p) → N} {α : ∀ x t, Times p →ₗ[ℝ] V (σ x t)}

theorem globalMap_sections (hα : ChartJointOne J I B σ α)
    (v : Values (duals C^∞⟮I, N; ℝ⟯ G) (globalFunctions hα.base))
    (hQ : ∀ f s, functionPart Q f s = anchorDerivation hρ (e s) f)
    (hv : ∀ η, v.value 0 (sectionDual e η) = globalOneForms hα η) :
    (globalMap v).Commutes Q (ManifoldScalar.dg J M p) ↔
      AnchorEquation σ ρ α ∧
      ∀ i l, (globalMap v).hom
        (Q.toLinearMap (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l)) =
        ManifoldScalar.d J M p (v.value i l) := by
  apply globalMap_commutes_iff v Q
  intro f x t u
  rw [functionPart_eq_sectionDual hρ e Q f (hQ f), hv,
    oneValue_globalOneForms, qFunction_apply, anchorFunction_apply]

end GlobalResolutions.Kernel.CE
