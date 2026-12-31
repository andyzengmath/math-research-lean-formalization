module

public import GlobalResolutions.FieldSimplexChange

@[expose] public section

/-!
# Pointwise form of the field comparison

The unsigned label contracts the field itself. A normalized generator
includes the suspension sign. Parameter substitutions leave all simplex
directions fixed.
-/

open Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE.FieldSimplex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {P : Set X} {p q r : ℕ}
    {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Finite C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Projective C^∞⟮I, N; ℝ⟯ (G i)]
    {Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G))}
    (a : FieldSimplex I N G Q P p)

theorem toSplit_unsigned (i : ℕ) (l : duals C^∞⟮I, N; ℝ⟯ G i)
    (x : P) (t : ordered p) (v : Fin (i + 1) → Times p) :
    ScalarFamily.value x (i + 1) t v (a.toSplit.map.hom (unsigned C^∞⟮I, N; ℝ⟯ G i l)) =
      FiberForm.contract (a.fields i).val l x t v :=
  familyFormMap_unsigned a.joint G a.fields i l x t v

theorem toSplit_symbol (i : ℕ) (l : duals C^∞⟮I, N; ℝ⟯ G i)
    (x : P) (t : ordered p) (v : Fin (i + 1) → Times p) :
    ScalarFamily.value x (i + 1) t v
        (a.toSplit.map.hom (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l)) =
      normSign i • FiberForm.contract (a.fields i).val l x t v :=
  familyFormMap_symbol a.joint G a.fields i l x t v

theorem anchor [FiniteDimensional ℝ F] [T2Space N] [IsManifold I ∞ N]
    (ρ : G 0 →ₗ[C^∞⟮I, N; ℝ⟯] Cₛ^∞⟮I; F, (TangentSpace I : N → Type _)⟯)
    (hQ : ∀ a g y, functionPart Q a g y = mfderiv I 𝓘(ℝ, ℝ) a y (ρ g y))
    (x : P) (t : ordered p) (u : Times p) :
    velocity I (a.base x) t u =
      anchorOfSections ρ (a.base x t) ((a.fields 0).val x t (fun _ => u)) :=
  ((equations_iff_anchor a.joint G a.fields Q ρ hQ).mp a.equations).1 x t u

theorem pullback_apply (τ : SimplexMap p q) (i : ℕ)
    (x : P) (s : ordered q) (v : Fin (i + 1) → Times q) :
    ((a.pullback τ).fields i).val x s v =
      (a.fields i).val x ⟨τ.map s, τ.mapsTo_ordered s.property⟩ (τ.linear ∘ v) := rfl

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {R : Set Y}
    {g : Y → X} (hg : SmoothParameter g R P)

theorem change_apply (i : ℕ) (y : R) (t : ordered p) (v : Fin (i + 1) → Times p) :
    ((a.change hg).fields i).val y t v =
      (a.fields i).val ⟨g y, hg.maps y.property⟩ t v := rfl

end GlobalResolutions.Kernel.CE.FieldSimplex
