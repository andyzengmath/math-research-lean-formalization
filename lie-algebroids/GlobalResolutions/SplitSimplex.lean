module

public import GlobalResolutions.CEExtension
public import GlobalResolutions.MCFunctionPullback

@[expose] public section

/-!
# Smooth simplices with their base maps

The base can vary from simplex to simplex. The scalar map acts on
the whole split algebra. Its target differential acts only in the
simplex directions.
-/

open Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {P : Set X} {p q r : ℕ}

/-- A simplex of the split source with fixed differential `Q`. -/
structure SplitSimplex (I : ModelWithCorners ℝ F H) (N : Type*) [TopologicalSpace N]
    [ChartedSpace H N] (E : ℕ → Type*) [∀ i, AddCommGroup (E i)]
    [∀ i, Module C^∞⟮I, N; ℝ⟯ (E i)] (Q : Differential (grading C^∞⟮I, N; ℝ⟯ E))
    (P : Set X) (p : ℕ) where
  base : P → ↥(ordered p) → N
  joint : Joint I base
  map : ScalarMap (grading C^∞⟮I, N; ℝ⟯ E) (ScalarFamily.ringGrade P p)
  coeff : map.comp (inclusion C^∞⟮I, N; ℝ⟯ E) = functions joint
  commutes : map.Commutes Q (ScalarFamily.dg P p)

namespace SplitSimplex

variable {E : ℕ → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (E i)]
    {Q : Differential (grading C^∞⟮I, N; ℝ⟯ E)}

@[ext] theorem ext {a b : SplitSimplex I N E Q P p} (hb : a.base = b.base)
    (hm : a.map = b.map) : a = b := by
  cases a
  cases b
  congr

theorem coeff_iff {σ : P → ↥(ordered p) → N} (h : Joint I σ)
    (Φ : ScalarMap (grading C^∞⟮I, N; ℝ⟯ E) (ScalarFamily.ringGrade P p)) :
    Φ.comp (inclusion C^∞⟮I, N; ℝ⟯ E) = functions h ↔
      ∀ f (x : P) (t : ordered p), (ScalarFamily.point x t).hom
        (Φ.hom (algebraMap C^∞⟮I, N; ℝ⟯ (Split C^∞⟮I, N; ℝ⟯ E) f)) = f (σ x t) := by
  let u := Φ.comp (inclusion C^∞⟮I, N; ℝ⟯ E)
  change u = functions h ↔ ∀ f x t, (ScalarFamily.point x t).hom (u.hom f) = f (σ x t)
  constructor
  · intro he f x t
    rw [he, point_functions]
  · exact functions_unique h u

theorem on_functions (a : SplitSimplex I N E Q P p) (f : C^∞⟮I, N; ℝ⟯)
    (x : P) (t : ordered p) :
    (ScalarFamily.point x t).hom
      (a.map.hom (algebraMap C^∞⟮I, N; ℝ⟯ (Split C^∞⟮I, N; ℝ⟯ E) f)) = f (a.base x t) :=
  (coeff_iff a.joint a.map).mp a.coeff f x t

end SplitSimplex

end GlobalResolutions.Kernel.CE
