module

public import GlobalResolutions.MCJointOne
public import GlobalResolutions.MCGlobalCovectors

@[expose] public section

/-!
# Checking the anchored one-form in local frames

The number of coordinates may vary with the base point. The anchor
is tested on an open set in the base and the coefficients extend in
the parameter and simplex variables together.
-/

open Set
open scoped ContDiff Manifold

namespace GlobalResolutions.Kernel.Bar.MCFunctions

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} [IsManifold I 1 N] {p : ℕ}
    {A : N → Type*} [∀ y, AddCommMonoid (A y)] [∀ y, Module ℝ (A y)]
    {ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y}

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    {σ : P → ↥(ordered p) → N} {α : ∀ x t, Times p →ₗ[ℝ] A (σ x t)}

/-- In local coordinates the form has smooth coefficients, and applying
the anchor to the coordinate vectors gives a smooth evaluation map.
The evaluation need only span the displayed value of the form. -/
def InLocalFrame (I : ModelWithCorners ℝ F H) [IsManifold I 1 N]
    (ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y) (σ : P → ↥(ordered p) → N)
    (α : ∀ x t, Times p →ₗ[ℝ] A (σ x t)) (x : P) (t : ordered p) (v : Times p) : Prop :=
  ∃ (n : ℕ) (U : Set N) (e : ∀ y, (Fin n → ℝ) →ₗ[ℝ] A y)
      (W : Set (E × Times p)) (c : E × Times p → Fin n → ℝ),
    IsOpen U ∧ σ x t ∈ U ∧
    ContMDiffOn (I.prod 𝓘(ℝ, Fin n → ℝ)) I.tangent ∞
      (fun z => (⟨z.1, ρ z.1 (e z.1 z.2)⟩ : TangentBundle I N)) (U ×ˢ univ) ∧
    IsOpen W ∧ (x.val, t.val) ∈ W ∧ ContDiffOn ℝ ∞ c W ∧
    ∀ (y : P) (s : ordered p), (y.val, s.val) ∈ W → α y s v = e (σ y s) (c (y.val, s.val))

/-- Shrink a local extension of the base map so that it stays inside
the coordinate neighborhood before evaluating the anchored vectors. -/
theorem InLocalFrame.extension {x : P} {t : ordered p} {v : Times p}
    (h : InLocalFrame I ρ σ α x t v)
    (hσ : ∃ (V : Set (E × Times p)) (g : E × Times p → N),
      IsOpen V ∧ (x.val, t.val) ∈ V ∧ ContMDiffOn 𝓘(ℝ, E × Times p) I ∞ g V ∧
      ∀ (y : P) (s : ordered p), (y.val, s.val) ∈ V → σ y s = g (y.val, s.val)) :
    ∃ (T : Set (E × Times p)) (a : E × Times p → TangentBundle I N),
      IsOpen T ∧ (x.val, t.val) ∈ T ∧ ContMDiffOn 𝓘(ℝ, E × Times p) I.tangent ∞ a T ∧
      ∀ (y : P) (s : ordered p), (y.val, s.val) ∈ T →
        (⟨σ y s, ρ (σ y s) (α y s v)⟩ : TangentBundle I N) = a (y.val, s.val) := by
  obtain ⟨n, U, e, W, c, hU, hx, he, hW, ht, hc, ha⟩ := h
  obtain ⟨V, g, hV, hm, hg, hbase⟩ := hσ
  let T := (V ∩ g ⁻¹' U) ∩ W
  have ho : IsOpen T := (hg.continuousOn.isOpen_inter_preimage hV hU).inter hW
  have hx' : g (x.val, t.val) ∈ U := hbase x t hm ▸ hx
  have hT : (x.val, t.val) ∈ T := ⟨⟨hm, hx'⟩, ht⟩
  have hgc := (hg.mono (show T ⊆ V from fun _ hz => hz.1.1)).prodMk
    (hc.contMDiffOn.mono inter_subset_right)
  refine ⟨T, _, ho, hT, he.comp hgc (fun _ hz => ⟨hz.1.2, mem_univ _⟩), ?_⟩
  intro y s hys
  rw [ha y s hys.2, hbase y s hys.1.1]
  rfl

theorem jointOne_anchored_of_local (hσ : Joint I σ)
    (h : ∀ x t v, InLocalFrame I ρ σ α x t v) :
    JointOne (A := TangentSpace I) I F σ (fun x t => (ρ (σ x t)).comp (α x t)) :=
  fun v x t => (h x t v).extension (hσ x t)

end

/-- For manifold parameters it suffices to check the coefficient extensions
at chart centers. The ambient neighborhood can depend on the simplex point. -/
theorem chartJointOne_anchored_of_local
    {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    {J : ModelWithCorners ℝ D K} {σ : M → ↥(ordered p) → N}
    {α : ∀ x t, Times p →ₗ[ℝ] A (σ x t)} (hσ : ChartJoint J I σ)
    (h : ∀ x t v, InLocalFrame I ρ
      (fun y : ↥((extChartAt J x).target) => σ ((extChartAt J x).symm y.val))
      (fun y => α ((extChartAt J x).symm y.val))
      ⟨extChartAt J x x, mem_extChartAt_target x⟩ t v) :
    ChartJointOne (A := TangentSpace I) J I F σ
      (fun x t => (ρ (σ x t)).comp (α x t)) := by
  intro v
  apply chartJoint_iff_local.mpr
  intro x t
  obtain ⟨V, g, ho, hm, hg, he⟩ := chartJoint_iff_local.mp hσ x t
  obtain ⟨T, a, hT, ht, ha, eq⟩ :=
    (h x t v).extension ⟨V, g, ho, hm, hg, fun y s => he y.val y.property s⟩
  exact ⟨T, a, hT, ht, ha, fun y hy s => eq ⟨y, hy⟩ s⟩

end GlobalResolutions.Kernel.Bar.MCFunctions
