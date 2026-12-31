module

public import GlobalResolutions.CEFamily
public import GlobalResolutions.CEFirstTensor
public import GlobalResolutions.CEDirection

@[expose] public section

/-!
# The full generator test for tensor input on parameter sets

The maps e evaluate degree-zero sections in the fibers over the base.
The first tensor gives the pointwise linear maps of the anchor equation.
The ranks of the fibers may vary with the point.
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
    (h : Joint I σ)

def familyDirection (x : P) (t : ordered p) :
    ScalarFamily.Space P p →+ (Times p →ₗ[ℝ] ℝ) :=
  (direction x.val t).comp (ScalarFamily.atParam x p).toLinearMap.toAddMonoidHom

theorem familyDirection_apply (x : P) (t : ordered p) (z : ScalarFamily.Space P p)
    (u : Times p) : familyDirection x t z u = ScalarFamily.oneValue x t u z :=
  direction_apply x.val t _ u

theorem familyDirection_coeff (x : P) (t : ordered p) (a : C^∞⟮I, N; ℝ⟯)
    (z : ScalarFamily.Space P p) (u : Times p) :
    familyDirection x t ((functions h).hom a * z) u =
      a (σ x t) * familyDirection x t z u := by
  have ha : (functions h).hom a ∈ ScalarFamily.part P p 0 := pullFunction_mem h a
  rw [familyDirection_apply, ScalarFamily.oneValue_mul ha, point_functions,
    familyDirection_apply]

variable {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)]
    {V : N → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
    (e : ∀ y, G 0 →+ V y)
    (he : ∀ y (a : C^∞⟮I, N; ℝ⟯) s, e y (a • s) = a y • e y s)
    (s : Tensors G (functions h) (ScalarFamily.gradedComm P p))

def familyOne (x : P) (t : ordered p) : Times p →ₗ[ℝ] V (σ x t) :=
  firstTensor G (functions h) (ScalarFamily.gradedComm P p)
    (fun a => a (σ x t)) (e (σ x t)) (familyDirection x t)
    (he (σ x t)) (familyDirection_coeff h x t) s

variable [∀ i, Module.Finite C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Projective C^∞⟮I, N; ℝ⟯ (G i)]

theorem familyOne_pair (l : duals C^∞⟮I, N; ℝ⟯ G 0) (x : P) (t : ordered p)
    (L : V (σ x t) →ₗ[ℝ] ℝ) (hl : ∀ z, l z (σ x t) = L (e (σ x t) z)) (u : Times p) :
    ScalarFamily.oneValue x t u
      ((tensorValues G (functions h) (ScalarFamily.gradedComm P p) s).value 0 l) =
      L (familyOne h e he s x t u) := by
  rw [← familyDirection_apply]
  exact firstTensor_pair G (functions h) (ScalarFamily.gradedComm P p) _ _ _
    (he (σ x t)) (familyDirection_coeff h x t) s l L hl u

theorem familyTensor_commutes_iff [FiniteDimensional ℝ F] [T2Space N] [IsManifold I ∞ N]
    (ρ : ∀ y, V y →ₗ[ℝ] TangentSpace I y)
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)))
    (hQ : ∀ a z y, functionPart Q a z y = anchorFunction ρ a y (e y z)) :
    let v := tensorValues G (functions h) (ScalarFamily.gradedComm P p) s
    (familyMap v).Commutes Q (ScalarFamily.dg P p) ↔
      AnchorEquation σ ρ (familyOne h e he s) ∧
      ∀ i l, (familyMap v).hom
        (Q.toLinearMap (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l)) =
        ScalarFamily.d P p (v.value i l) := by
  intro v
  apply familyMap_commutes_iff v Q
  intro a x t u
  exact familyOne_pair h e he s _ x t (anchorFunction ρ a (σ x t))
    (fun z => hQ a z (σ x t)) u

end GlobalResolutions.Kernel.CE
