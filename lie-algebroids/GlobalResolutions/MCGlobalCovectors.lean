module

public import GlobalResolutions.MCGlobalFunctions
public import GlobalResolutions.MCCovectors

@[expose] public section

/-!
# Evaluation of degree-one generators over parameter manifolds
-/

open Bundle Set
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.Bar.MCFunctions

open ManifoldScalar ProjectiveFrame

variable {D K M F H N : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace N] [ChartedSpace H N]
    {J : ModelWithCorners ℝ D K} {I : ModelWithCorners ℝ F H}
    {p q : ℕ} {σ : M → ↥(ordered p) → N}
    {A : N → Type*} [∀ y, AddCommMonoid (A y)] [∀ y, Module ℝ (A y)]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace (TotalSpace B A)] [∀ y, TopologicalSpace (A y)] [FiberBundle B A]
    {α : ∀ (x : M) (t : ordered p), Times p →ₗ[ℝ] A (σ x t)}

/-- Smoothness of a degree-one datum on a parameter manifold, tested on
constant simplex directions with values in the actual total space. -/
def ChartJointOne (J : ModelWithCorners ℝ D K) (I : ModelWithCorners ℝ F H)
    (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace (TotalSpace B A)] [FiberBundle B A]
    (σ : M → ↥(ordered p) → N) (α : ∀ x t, Times p →ₗ[ℝ] A (σ x t)) : Prop :=
  ∀ v, ChartJoint J (I.prod 𝓘(ℝ, B)) (fun x t => (⟨σ x t, α x t v⟩ : TotalSpace B A))

theorem ChartJointOne.base (hα : ChartJointOne J I B σ α) : ChartJoint J I σ :=
  (hα 0).comp (Bundle.contMDiff_proj A)

theorem ChartJointOne.change (hα : ChartJointOne J I B σ α)
    {D' K' M' : Type*} [NormedAddCommGroup D'] [NormedSpace ℝ D']
    [TopologicalSpace K'] [TopologicalSpace M'] [ChartedSpace K' M']
    {J' : ModelWithCorners ℝ D' K'} {φ : M' → M} (hφ : ManifoldParameter J' J φ) :
    ChartJointOne J' I B (σ ∘ φ) (fun y => α (φ y)) :=
  fun v => (hα v).change hφ

theorem ChartJointOne.simplex (hα : ChartJointOne J I B σ α) (τ : SimplexMap p q) :
    ChartJointOne J I B (fun x (s : ordered q) => σ x ⟨τ.map s, τ.mapsTo_ordered s.property⟩)
      (fun x s => (α x ⟨τ.map s, τ.mapsTo_ordered s.property⟩).comp τ.linear.toLinearMap) :=
  fun v => (hα (τ.linear v)).simplex τ

theorem ChartJointOne.smooth_eval (hα : ChartJointOne J I B σ α) (η : covectors I B A)
    (v : Times p) (x : M) : ChartSmoothAt J
      (asForm (fun z : M × Times p =>
        onTimes (fun t => (η.val (σ z.1 t)).comp (α z.1 t)) z.2 v)) x := by
  apply chart_function
  simp only [onTimes_apply]
  exact (hα v).comp (smooth_covector η)

variable (hα : ChartJointOne J I B σ α)

def globalCovector (η : covectors I B A) : Space J M p :=
  ofLinear J (hα.smooth_eval η)

theorem globalCovector_mem (η : covectors I B A) : globalCovector hα η ∈ part J M p 1 :=
  ofLinear_mem _

theorem oneValue_globalCovector (η : covectors I B A)
    (x : M) (t : ordered p) (v : Times p) :
    oneValue J x t v (globalCovector hα η) = η.val (σ x t) (α x t v) := by
  rw [globalCovector, oneValue_ofLinear, onTimes_apply]
  rfl

/-- Global relative one-forms obtained from smooth fiberwise linear functions. -/
def globalOneForms : covectors I B A →ₗ[ℝ] Space J M p where
  toFun := globalCovector hα
  map_add' η ζ := by
    refine ext_one (globalCovector_mem hα _) (add_mem (globalCovector_mem hα η)
      (globalCovector_mem hα ζ)) fun x t v => ?_
    rw [map_add, oneValue_globalCovector, oneValue_globalCovector, oneValue_globalCovector]
    rfl
  map_smul' c η := by
    refine ext_one (globalCovector_mem hα _) (Submodule.smul_mem _ c (globalCovector_mem hα η))
      fun x t v => ?_
    rw [RingHom.id_apply, map_smul, oneValue_globalCovector, oneValue_globalCovector]
    rfl

theorem oneValue_globalOneForms (η : covectors I B A) (x : M) (t : ordered p) (v : Times p) :
    oneValue J x t v (globalOneForms hα η) = η.val (σ x t) (α x t v) :=
  oneValue_globalCovector hα η x t v

theorem globalOneForms_scale (f : C^∞⟮I, N; ℝ⟯) (η : covectors I B A) :
    globalOneForms hα (scale f η) =
      (globalFunctions hα.base).hom f * globalOneForms hα η := by
  have hf : (globalFunctions hα.base).hom f ∈ part J M p 0 :=
    function_mem (hα.base.function f)
  refine ext_one (globalCovector_mem hα _) ((ringGrade J M p).mul_mem hf
    (globalCovector_mem hα η)) fun x t v => ?_
  rw [oneValue_globalOneForms, oneValue_mul hf, point_globalFunctions,
    oneValue_globalOneForms, scale_apply]

theorem globalOneForms_change {D' K' M' : Type*} [NormedAddCommGroup D'] [NormedSpace ℝ D']
    [TopologicalSpace K'] [TopologicalSpace M'] [ChartedSpace K' M']
    {J' : ModelWithCorners ℝ D' K'} {φ : M' → M} (hφ : ManifoldParameter J' J φ) (η : covectors I B A) :
    globalOneForms (hα.change hφ) η = (change hφ p).hom (globalOneForms hα η) := by
  refine ext_one (globalCovector_mem (hα.change hφ) η)
    ((change hφ p).preserves (globalCovector_mem hα η)) fun y t v => ?_
  rw [oneValue_change, oneValue_globalOneForms, oneValue_globalOneForms]
  rfl

theorem globalOneForms_pullback (τ : SimplexMap p q) (η : covectors I B A) :
    globalOneForms (hα.simplex τ) η = (pullback τ J M).hom (globalOneForms hα η) := by
  refine ext_one (globalCovector_mem (hα.simplex τ) η)
    ((pullback τ J M).preserves (globalCovector_mem hα η)) fun x t v => ?_
  rw [oneValue_pullback, oneValue_globalOneForms, oneValue_globalOneForms]
  rfl

end GlobalResolutions.Kernel.Bar.MCFunctions
