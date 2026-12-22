module

public import HomDescent.Reconstruction
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Smooth tensor generators and finite-level projections

The smooth tensor is the separated completion from Lemma 3.1. Its pure
tensors have dense span, and projection to a Banach tensor applies the
coefficient projection while retaining the fiber.
-/

@[expose] public section

noncomputable section
open scoped TensorProduct

namespace HomDescent

/-- Bundle a jointly continuous bilinear map in the topology of bounded convergence. -/
def curryJoint {S C Y : Type*}
    [AddCommGroup S] [Module ℂ S] [TopologicalSpace S]
    [IsTopologicalAddGroup S] [ContinuousConstSMul ℂ S]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousConstSMul ℂ Y]
    (f : S →ₗ[ℂ] C →ₗ[ℂ] Y) (hf : Continuous fun z : S × C ↦ f z.1 z.2) :
    S →L[ℂ] C →L[ℂ] Y :=
  let g : S →ₗ[ℂ] (C →L[ℂ] Y) :=
    { toFun := fun x ↦ ⟨f x, hf.comp (.prodMk_right x)⟩
      map_add' := by
        intro x y
        apply ContinuousLinearMap.ext
        intro c
        change f (x + y) c = f x c + f y c
        rw [map_add, LinearMap.add_apply]
      map_smul' := by
        intro z x
        apply ContinuousLinearMap.ext
        intro c
        change f (z • x) c = z • f x c
        rw [map_smul, LinearMap.smul_apply] }
  ⟨g, ContinuousLinearMap.continuous_of_continuous_uncurry g hf⟩

namespace Shifted

universe ui ub uc ue ux

variable (A : Shifted.{ui,ub,uc,ue,ux}) (i : A.I) {S : Type*} [AddCommGroup S] [Module ℂ S]
  (p : ∀ r, S →ₗ[ℂ] A.E i r)

def tensorPure : S →ₗ[ℂ] A.C i →ₗ[ℂ] A.tensorCompletion i p :=
  (TensorProduct.mk ℂ S (A.C i)).compr₂ (A.includeTensor i p)

theorem tensorPure_dense :
    Dense (Submodule.span ℂ (Set.range fun z : S × A.C i ↦ A.tensorPure i p z.1 z.2) :
      Set (A.tensorCompletion i p)) := by
  refine Dense.mono ?_ (A.includeTensor_dense i p)
  rintro _ ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | tmul x c => exact Submodule.subset_span ⟨(x, c), rfl⟩
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

/-- Evaluation at a coordinate of the shifted cofinal tail. -/
def tensorEval (n : ℕ) : A.tensorCompletion i p →L[ℂ] (A.tensor i (A.index i n)).X :=
  (ContinuousLinearMap.proj n).comp (A.tensorCompletion i p).subtypeL

theorem tensorEval_pure (n : ℕ) (x : S) (c : A.C i) :
    A.tensorEval i p n (A.tensorPure i p x c) =
      (A.tensor i (A.index i n)).tmul (p (A.index i n) x) c := rfl

theorem tensorEval_dense (n : ℕ) (hp : DenseRange (p (A.index i n))) :
    DenseRange (A.tensorEval i p n) := by
  intro y
  refine closure_mono ?_ ((A.tensor i (A.index i n)).project_dense _ hp y)
  rintro _ ⟨t, rfl⟩
  exact ⟨A.includeTensor i p t, rfl⟩

/-- A bounded map out of one coefficient level induces a map of completed tensors. -/
def tensorProject {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) (Q : Projective.{_,uc,ux} E (A.C i)) (V : A.E i (A.index i n) →L[ℂ] E) :
    A.tensorCompletion i p →L[ℂ] Q.X :=
  ((A.tensor i (A.index i n)).map Q V).comp (A.tensorEval i p n)

theorem tensorProject_pure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) (Q : Projective.{_,uc,ux} E (A.C i)) (V : A.E i (A.index i n) →L[ℂ] E)
    (x : S) (c : A.C i) :
    A.tensorProject i p n Q V (A.tensorPure i p x c) = Q.tmul (V (p (A.index i n) x)) c := by
  rw [tensorProject, ContinuousLinearMap.comp_apply, tensorEval_pure, Projective.map_tmul]

/-- Reach any original coefficient index by projecting down from the shifted tail. -/
def tensorLevel (r : ℕ) : A.tensorCompletion i p →L[ℂ] (A.tensor i r).X :=
  A.tensorProject i p r (A.tensor i r)
    (A.p i (show r ≤ A.index i r from Nat.le_add_left r _))

def coefficientSeminorms : SeminormFamily ℂ S ℕ :=
  fun r ↦ (normSeminorm ℂ (A.E i r)).comp (p r)

variable [TopologicalSpace S]

/-- The coefficient topology is defined by the norms of its dense projections. -/
structure DefiningProjections : Prop where
  compatible : ∀ {m n} (h : n ≤ m) x, A.p i h (p m x) = p n x
  dense : ∀ r, DenseRange (p r)
  topology : WithSeminorms (A.coefficientSeminorms i p)

namespace DefiningProjections

variable {A i p} (h : A.DefiningProjections i p)

include h

theorem monotone : Monotone (A.coefficientSeminorms i p) := by
  intro n m hnm x
  change ‖p n x‖ ≤ ‖p m x‖
  rw [← h.compatible hnm]
  exact ((A.p i hnm).le_of_opNorm_le (A.p_norm i hnm) _).trans_eq (one_mul _)

theorem continuous (r : ℕ) : Continuous (p r) := by
  have := h.topology.isTopologicalAddGroup
  apply (norm_withSeminorms ℂ (A.E i r)).continuous_of_continuous_comp (p r)
  exact fun _ ↦ h.topology.continuous_seminorm r

theorem joint : Continuous (fun z : S × A.C i ↦ A.tensorPure i p z.1 z.2) := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  refine continuous_pi fun n ↦ ?_
  change Continuous fun z : S × A.C i ↦
    (A.tensor i (A.index i n)).tmul (p (A.index i n) z.1) z.2
  exact ((A.tensor i (A.index i n)).tmul.continuous.comp
    ((h.continuous _).comp continuous_fst)).clm_apply continuous_snd

theorem level_pure (r : ℕ) (x : S) (c : A.C i) :
    A.tensorLevel i p r (A.tensorPure i p x c) = (A.tensor i r).tmul (p r x) c := by
  rw [tensorLevel, tensorProject_pure, h.compatible]

theorem level_dense (r : ℕ) : DenseRange (A.tensorLevel i p r) := by
  intro y
  refine closure_mono ?_ ((A.tensor i r).project_dense (p r) (h.dense r) y)
  rintro _ ⟨t, rfl⟩
  refine ⟨A.includeTensor i p t, ?_⟩
  induction t using TensorProduct.inductionOn with
  | tmul x c => exact h.level_pure r x c
  | add u v hu hv => simp only [map_add, hu, hv]

theorem level_compatible {m n : ℕ} (hm : n ≤ m) :
    ((A.tensor i m).map (A.tensor i n) (A.p i hm)).comp (A.tensorLevel i p m) =
      A.tensorLevel i p n := by
  apply ContinuousLinearMap.ext_on (A.tensorPure_dense i p)
  rintro _ ⟨⟨x, c⟩, rfl⟩
  change (A.tensor i m).map (A.tensor i n) (A.p i hm)
    (A.tensorLevel i p m (A.tensorPure i p x c)) = A.tensorLevel i p n (A.tensorPure i p x c)
  rw [h.level_pure, Projective.map_tmul, h.compatible, h.level_pure]

/-- The curried pure tensor for the free base change. -/
def tmul : S →L[ℂ] A.C i →L[ℂ] A.tensorCompletion i p := by
  have := h.topology.isTopologicalAddGroup
  have := h.topology.continuousSMul
  exact curryJoint (A.tensorPure i p) h.joint

theorem tmul_apply (x : S) (c : A.C i) : h.tmul x c = A.tensorPure i p x c := rfl

end DefiningProjections
end Shifted
end HomDescent
