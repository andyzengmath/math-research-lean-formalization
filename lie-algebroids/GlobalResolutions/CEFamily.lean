module

public import GlobalResolutions.CEFunctionPart
public import GlobalResolutions.MCAnchored

@[expose] public section

/-!
# Extension into smooth relative forms on a parameter set

The rule for the coefficient differential specifies what the degree-one
evaluation on Qf is. It uses only the fiberwise anchor and the given
degree-one datum. The tangent equation is then equivalent to the first
part of the dg condition, in every direction, including at a face.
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

variable {h : Joint I σ}

def familyMap (v : Values E (functions h)) :
    ScalarMap (grading C^∞⟮I, N; ℝ⟯ E) (ScalarFamily.ringGrade P p) :=
  v.extend (ScalarFamily.gradedComm P p)

theorem familyMap_point (v : Values E (functions h)) (f : C^∞⟮I, N; ℝ⟯)
    (x : P) (t : ordered p) :
    (ScalarFamily.point x t).hom ((familyMap v).hom
      (algebraMap C^∞⟮I, N; ℝ⟯ (Split C^∞⟮I, N; ℝ⟯ E) f)) = f (σ x t) := by
  rw [familyMap, Values.extend_coeff, point_functions]

variable [FiniteDimensional ℝ F] [T2Space N] [IsManifold I ∞ N]
    {V : N → Type*} [∀ y, AddCommMonoid (V y)] [∀ y, Module ℝ (V y)]
    {ρ : ∀ y, V y →ₗ[ℝ] TangentSpace I y}
    {α : ∀ x t, Times p →ₗ[ℝ] V (σ x t)}

theorem familyMap_commutes_iff (v : Values E (functions h))
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ E))
    (hQ : ∀ f x t u, ScalarFamily.oneValue x t u (v.value 0 (functionPart Q f)) =
      anchorFunction ρ f (σ x t) (α x t u)) :
    (familyMap v).Commutes Q (ScalarFamily.dg P p) ↔
      AnchorEquation σ ρ α ∧
      ∀ i l, (familyMap v).hom (Q.toLinearMap (symbol C^∞⟮I, N; ℝ⟯ E i l)) =
        ScalarFamily.d P p (v.value i l) := by
  rw [familyMap, v.commutes_iff_functionPart]
  refine and_congr_left' ?_
  rw [← d_functions_pointwise h ρ α]
  constructor
  · intro hf f x t u
    exact (congrArg (ScalarFamily.oneValue x t u) (hf f)).trans (hQ f x t u)
  · intro hf f
    have hz := (functions h).preserves (RingGrade.base_zero _ f)
    exact ScalarFamily.ext_one ((ScalarFamily.dg P p).degree hz)
      (v.degree_mem 0 _) fun x t u => (hf f x t u).trans (hQ f x t u).symm

end GlobalResolutions.Kernel.CE
