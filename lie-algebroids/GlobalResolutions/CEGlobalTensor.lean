module

public import GlobalResolutions.CEGlobal
public import GlobalResolutions.CEFirstTensor
public import GlobalResolutions.CEDirection

@[expose] public section

/-!
# The full generator test for tensor input in parameter charts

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

variable {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M] {J : ModelWithCorners ℝ D K}
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {p : ℕ} {σ : M → ↥(ordered p) → N}
    (h : ChartJoint J I σ)

def globalDirection (J : ModelWithCorners ℝ D K) (x : M) (t : ordered p) :
    ManifoldScalar.Space J M p →+ (Times p →ₗ[ℝ] ℝ) :=
  (direction x t).comp (ManifoldScalar.atParam J x p).toLinearMap.toAddMonoidHom

theorem globalDirection_apply (x : M) (t : ordered p) (z : ManifoldScalar.Space J M p)
    (u : Times p) : globalDirection J x t z u = ManifoldScalar.oneValue J x t u z :=
  direction_apply x t _ u

theorem globalDirection_coeff (x : M) (t : ordered p) (a : C^∞⟮I, N; ℝ⟯)
    (z : ManifoldScalar.Space J M p) (u : Times p) :
    globalDirection J x t ((globalFunctions h).hom a * z) u =
      a (σ x t) * globalDirection J x t z u := by
  have ha : (globalFunctions h).hom a ∈ ManifoldScalar.part J M p 0 := ManifoldScalar.function_mem (h.function a)
  rw [globalDirection_apply, ManifoldScalar.oneValue_mul ha, point_globalFunctions,
    globalDirection_apply]

variable {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)]
    {V : N → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
    (e : ∀ y, G 0 →+ V y)
    (he : ∀ y (a : C^∞⟮I, N; ℝ⟯) s, e y (a • s) = a y • e y s)
    (s : Tensors G (globalFunctions h) (ManifoldScalar.gradedComm J M p))

def globalOne (x : M) (t : ordered p) : Times p →ₗ[ℝ] V (σ x t) :=
  firstTensor G (globalFunctions h) (ManifoldScalar.gradedComm J M p)
    (fun a => a (σ x t)) (e (σ x t)) (globalDirection J x t)
    (he (σ x t)) (globalDirection_coeff h x t) s

variable [∀ i, Module.Finite C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Projective C^∞⟮I, N; ℝ⟯ (G i)]

theorem globalOne_pair (l : duals C^∞⟮I, N; ℝ⟯ G 0) (x : M) (t : ordered p)
    (L : V (σ x t) →ₗ[ℝ] ℝ) (hl : ∀ z, l z (σ x t) = L (e (σ x t) z)) (u : Times p) :
    ManifoldScalar.oneValue J x t u
      ((tensorValues G (globalFunctions h) (ManifoldScalar.gradedComm J M p) s).value 0 l) =
      L (globalOne h e he s x t u) := by
  rw [← globalDirection_apply]
  exact firstTensor_pair G (globalFunctions h) (ManifoldScalar.gradedComm J M p) _ _ _
    (he (σ x t)) (globalDirection_coeff h x t) s l L hl u

theorem globalTensor_commutes_iff [FiniteDimensional ℝ F] [T2Space N] [IsManifold I ∞ N]
    (ρ : ∀ y, V y →ₗ[ℝ] TangentSpace I y)
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)))
    (hQ : ∀ a z y, functionPart Q a z y = anchorFunction ρ a y (e y z)) :
    let v := tensorValues G (globalFunctions h) (ManifoldScalar.gradedComm J M p) s
    (globalMap v).Commutes Q (ManifoldScalar.dg J M p) ↔
      AnchorEquation σ ρ (globalOne h e he s) ∧
      ∀ i l, (globalMap v).hom
        (Q.toLinearMap (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l)) =
        ManifoldScalar.d J M p (v.value i l) := by
  intro v
  apply globalMap_commutes_iff v Q
  intro a x t u
  exact globalOne_pair h e he s _ x t (anchorFunction ρ a (σ x t))
    (fun z => hQ a z (σ x t)) u

end GlobalResolutions.Kernel.CE
