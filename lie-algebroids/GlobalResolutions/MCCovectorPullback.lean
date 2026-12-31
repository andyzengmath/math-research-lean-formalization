module

public import GlobalResolutions.MCCovectors
public import GlobalResolutions.MCJointOne
public import GlobalResolutions.MCFunctionPullback
public import GlobalResolutions.MCOneForm

@[expose] public section

/-!
# Fiberwise evaluation as a smooth relative one-form
-/

open Bundle Set
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.Bar.MCFunctions

open ScalarFamily

variable {E F H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace N] [ChartedSpace H N] {I : ModelWithCorners ℝ F H}
    {P : Set E} {p q : ℕ} {σ : P → ↥(ordered p) → N}
    {A : N → Type*} [∀ y, AddCommMonoid (A y)] [∀ y, Module ℝ (A y)]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace (TotalSpace B A)] [∀ y, TopologicalSpace (A y)] [FiberBundle B A]
    {α : ∀ (x : P) (t : ordered p), Times p →ₗ[ℝ] A (σ x t)} (hα : JointOne I B σ α)

/-- A smooth covector paired with the degree-one datum has smooth
coefficients in every constant direction. -/
theorem JointOne.smooth_eval (hα : JointOne I B σ α) (η : covectors I B A) (v : Times p) :
    SmoothParameter (fun z => onProduct
      (fun x t => (η.val (σ x t)).comp (α x t)) z v) (P ×ˢ ordered p) univ := by
  have he : (fun z => onProduct (fun x t => (η.val (σ x t)).comp (α x t)) z v) =
      onProduct (fun x t => η.val (σ x t) (α x t v)) := by
    funext z
    unfold onProduct
    split <;> rfl
  rw [he]
  exact ((hα v).comp (smooth_covector η)).scalar

def pullCovector (η : covectors I B A) : Space P p :=
  ofLinear (hα.smooth_eval η)

theorem pullCovector_mem (η : covectors I B A) : pullCovector hα η ∈ part P p 1 :=
  ofLinear_mem _

theorem oneValue_pullCovector (η : covectors I B A)
    (x : P) (t : ordered p) (v : Times p) :
    oneValue x t v (pullCovector hα η) = η.val (σ x t) (α x t v) := by
  rw [pullCovector, oneValue_ofLinear, onProduct_apply]
  rfl

/-- The pullback on fiber-linear generators of CE degree one. -/
def oneForms : covectors I B A →ₗ[ℝ] Space P p where
  toFun := pullCovector hα
  map_add' η ζ := by
    refine ext_one (pullCovector_mem hα _) (add_mem (pullCovector_mem hα η)
      (pullCovector_mem hα ζ)) fun x t v => ?_
    rw [map_add, oneValue_pullCovector, oneValue_pullCovector, oneValue_pullCovector]
    rfl
  map_smul' c η := by
    refine ext_one (pullCovector_mem hα _) (Submodule.smul_mem _ c (pullCovector_mem hα η))
      fun x t v => ?_
    rw [RingHom.id_apply, map_smul, oneValue_pullCovector, oneValue_pullCovector]
    rfl

theorem oneValue_oneForms (η : covectors I B A) (x : P) (t : ordered p) (v : Times p) :
    oneValue x t v (oneForms hα η) = η.val (σ x t) (α x t v) :=
  oneValue_pullCovector hα η x t v

/-- The coefficient relation uses pullback of smooth functions. -/
theorem oneForms_scale (f : C^∞⟮I, N; ℝ⟯) (η : covectors I B A) :
    oneForms hα (scale f η) = (functions hα.base).hom f * oneForms hα η := by
  refine ext_one (pullCovector_mem hα _) (ScalarFamily.mul_mem (pullFunction_mem hα.base f)
    (pullCovector_mem hα η)) fun x t v => ?_
  have hf : (functions hα.base).hom f ∈ part P p 0 := pullFunction_mem hα.base f
  rw [oneValue_oneForms, oneValue_mul hf, point_functions,
    oneValue_oneForms, scale_apply]

theorem oneForms_change {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {Q : Set D} {g : D → E} (hg : SmoothParameter g Q P) (η : covectors I B A) :
    oneForms (hα.change hg) η = (change hg p).hom (oneForms hα η) := by
  refine ext_one (pullCovector_mem (hα.change hg) η)
    ((change hg p).preserves (pullCovector_mem hα η)) fun y t v => ?_
  rw [oneValue_change, oneValue_oneForms, oneValue_oneForms]

theorem oneForms_pullback (τ : SimplexMap p q) (η : covectors I B A) :
    oneForms (hα.simplex τ) η = (pullback τ P).hom (oneForms hα η) := by
  refine ext_one (pullCovector_mem (hα.simplex τ) η)
    ((pullback τ P).preserves (pullCovector_mem hα η)) fun x t v => ?_
  rw [oneValue_pullback, oneValue_oneForms, oneValue_oneForms]
  rfl

end GlobalResolutions.Kernel.Bar.MCFunctions
