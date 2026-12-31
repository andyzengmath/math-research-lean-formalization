module

public import GlobalResolutions.MCJointPullback
public import Mathlib.Geometry.Manifold.VectorBundle.Basic

@[expose] public section

/-!
# The degree-one datum along the whole base simplex
-/

open Bundle Set
open scoped ContDiff Manifold

namespace GlobalResolutions.Kernel.Bar.MCFunctions

variable {E F H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace N] [ChartedSpace H N] {I : ModelWithCorners ℝ F H}
    {P : Set E} {p q : ℕ} {σ : P → ↥(ordered p) → N}
    {A : N → Type*} [∀ y, AddCommMonoid (A y)] [∀ y, Module ℝ (A y)]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace (TotalSpace B A)] [∀ y, TopologicalSpace (A y)] [FiberBundle B A]
    {α : ∀ (x : P) (t : ordered p), Times p →ₗ[ℝ] A (σ x t)}

/-- Evaluating the relative one-form on each fixed direction gives a
jointly smooth map into the total space of the degree-zero bundle. -/
def JointOne (I : ModelWithCorners ℝ F H) (B : Type*) [NormedAddCommGroup B]
    [NormedSpace ℝ B] [TopologicalSpace (TotalSpace B A)] [FiberBundle B A]
    (σ : P → ↥(ordered p) → N) (α : ∀ x t, Times p →ₗ[ℝ] A (σ x t)) : Prop :=
  ∀ v, Joint (I.prod 𝓘(ℝ, B)) (fun x t => (⟨σ x t, α x t v⟩ : TotalSpace B A))

theorem JointOne.base (hα : JointOne I B σ α) : Joint I σ :=
  (hα 0).comp (Bundle.contMDiff_proj A)

theorem JointOne.change {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {Q : Set D} {g : D → E} (hα : JointOne I B σ α) (hg : SmoothParameter g Q P) :
    JointOne I B (fun y : Q => σ ⟨g y, hg.maps y.property⟩)
      (fun y => α ⟨g y, hg.maps y.property⟩) :=
  fun v => (hα v).change hg

theorem JointOne.simplex (hα : JointOne I B σ α) (τ : SimplexMap p q) :
    JointOne I B (fun x (s : ordered q) => σ x ⟨τ.map s, τ.mapsTo_ordered s.property⟩)
      (fun x s => (α x ⟨τ.map s, τ.mapsTo_ordered s.property⟩).comp τ.linear.toLinearMap) :=
  fun v => (hα (τ.linear v)).simplex τ

/-- It suffices to have a smooth extension of the total-space map with
a variable input vector near every point. -/
theorem jointOne_of_local (I : ModelWithCorners ℝ F H)
    (h : ∀ (x : P) (t : ordered p) (v : Times p),
      ∃ (W : Set ((E × Times p) × Times p)) (g : (E × Times p) × Times p → TotalSpace B A),
        IsOpen W ∧ ((x.val, t.val), v) ∈ W ∧
        ContMDiffOn 𝓘(ℝ, (E × Times p) × Times p) (I.prod 𝓘(ℝ, B)) ∞ g W ∧
        ∀ (y : P) (s : ordered p) (w : Times p), ((y.val, s.val), w) ∈ W →
          (⟨σ y s, α y s w⟩ : TotalSpace B A) = g ((y.val, s.val), w)) :
    JointOne I B σ α := by
  intro v x t
  obtain ⟨W, g, ho, hm, hg, he⟩ := h x t v
  let k : E × Times p → (E × Times p) × Times p := fun z => (z, v)
  have hk : ContDiff ℝ ∞ k := contDiff_id.prodMk contDiff_const
  exact ⟨k ⁻¹' W, g ∘ k, ho.preimage hk.continuous, hm,
    hg.comp hk.contMDiff.contMDiffOn Subset.rfl, fun y s => he y s v⟩

end GlobalResolutions.Kernel.Bar.MCFunctions
