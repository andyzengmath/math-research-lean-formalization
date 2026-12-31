module

public import GlobalResolutions.MCVelocity
public import GlobalResolutions.ScalarFamilyParameter

@[expose] public section

/-!
# Smooth maps on families of closed simplices

The target can be empty. We use local extensions only at points of the
product, so there is no choice of a base point in the target.
-/

open Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace GlobalResolutions.Kernel.Bar.MCFunctions

section

variable {E : Type*} {P : Set E} {p : ℕ}

/-- A zero extension for representing scalar data. All smoothness and
derivative statements below concern the restriction to the product. -/
def onProduct {V : Type*} [Zero V] (u : P → ↥(ordered p) → V) (z : E × Times p) : V := by
  classical
  exact if hz : z ∈ P ×ˢ ordered p then u ⟨z.1, hz.1⟩ ⟨z.2, hz.2⟩ else 0

@[simp]
theorem onProduct_apply {V : Type*} [Zero V] (u : P → ↥(ordered p) → V)
    (x : P) (t : ordered p) : onProduct u (x.val, t.val) = u x t := by
  rw [onProduct, dite_eq_left (show (x.val, t.val) ∈ P ×ˢ ordered p from
    ⟨x.property, t.property⟩)]

end

variable {E F H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace N] [ChartedSpace H N] {I : ModelWithCorners ℝ F H}
    {P : Set E} {p q : ℕ} {σ : P → ↥(ordered p) → N}

/-- The base map admits joint local extensions near every parameter and simplex
point. Its domain is the product of the actual parameter set and closed simplex. -/
def Joint (I : ModelWithCorners ℝ F H) (σ : P → ↥(ordered p) → N) : Prop :=
  ∀ (x : P) (t : ordered p), ∃ (W : Set (E × Times p)) (g : E × Times p → N),
    IsOpen W ∧ (x.val, t.val) ∈ W ∧ ContMDiffOn 𝓘(ℝ, E × Times p) I ∞ g W ∧
    ∀ (y : P) (s : ordered p), (y.val, s.val) ∈ W → σ y s = g (y.val, s.val)

/-- The local extension condition used in the projective frame construction. -/
theorem joint_iff (I : ModelWithCorners ℝ F H) (P : Set E) (u : E × Times p → N) :
    Joint I (fun (x : P) (t : ordered p) => u (x.val, t.val)) ↔
      ∀ z ∈ P ×ˢ ordered p, ∃ (W : Set (E × Times p)) (g : E × Times p → N),
        IsOpen W ∧ z ∈ W ∧ ContMDiffOn 𝓘(ℝ, E × Times p) I ∞ g W ∧
        EqOn u g ((P ×ˢ ordered p) ∩ W) := by
  constructor
  · rintro h ⟨x, t⟩ ⟨hx, ht⟩
    obtain ⟨W, g, ho, hm, hg, he⟩ := h ⟨x, hx⟩ ⟨t, ht⟩
    exact ⟨W, g, ho, hm, hg, fun z hz => he ⟨z.1, hz.1.1⟩ ⟨z.2, hz.1.2⟩ hz.2⟩
  · intro h x t
    obtain ⟨W, g, ho, hm, hg, he⟩ := h (x.val, t.val) ⟨x.property, t.property⟩
    exact ⟨W, g, ho, hm, hg, fun y s hy => he ⟨⟨y.property, s.property⟩, hy⟩⟩

theorem Joint.of_contMDiff {g : E × Times p → N}
    (hg : ContMDiff 𝓘(ℝ, E × Times p) I ∞ g) (P : Set E) :
    Joint I (fun (x : P) (t : ordered p) => g (x.val, t.val)) :=
  fun _ _ => ⟨univ, g, isOpen_univ, mem_univ _, hg.contMDiffOn, fun _ _ _ => rfl⟩

theorem Joint.comp {G K M : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    {J : ModelWithCorners ℝ G K} {f : N → M} (hσ : Joint I σ)
    (hf : ContMDiff I J ∞ f) : Joint J (fun x t => f (σ x t)) := by
  intro x t
  obtain ⟨W, g, ho, hm, hg, he⟩ := hσ x t
  exact ⟨W, f ∘ g, ho, hm, hf.comp_contMDiffOn hg, fun y s hy => congrArg f (he y s hy)⟩

/-- Joint smoothness supplies intrinsic smoothness on each closed slice. -/
theorem Joint.slice (hσ : Joint I σ) (x : P) :
    ContMDiffOn 𝓘(ℝ, Times p) I ∞ (onTimes (σ x)) (ordered p) := by
  intro t ht
  obtain ⟨W, g, ho, hm, hg, he⟩ := hσ x ⟨t, ht⟩
  let i : Times p → E × Times p := fun s => (x.val, s)
  have hi : ContDiff ℝ ∞ i := contDiff_const.prodMk contDiff_id
  have h := (hg.contMDiffAt (ho.mem_nhds hm)).comp t hi.contMDiff.contMDiffAt
  have eq (s : Times p) (hs : s ∈ ordered p) (hw : i s ∈ W) :
      onTimes (σ x) s = (g ∘ i) s :=
    (onTimes_apply (σ x) ⟨s, hs⟩).trans (he x ⟨s, hs⟩ hw)
  refine h.contMDiffWithinAt.congr_of_eventuallyEq ?_ (eq t ht hm)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hi.continuous.continuousAt.preimage_mem_nhds
      (ho.mem_nhds hm))] with s hs hw
  exact eq s hs hw

theorem Joint.scalar {u : P → ↥(ordered p) → ℝ} (hu : Joint 𝓘(ℝ, ℝ) u) :
    SmoothParameter (onProduct u) (P ×ˢ ordered p) univ := by
  refine ⟨mapsTo_univ _ _, ?_⟩
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  obtain ⟨W, g, ho, hm, hg, he⟩ := hu ⟨x, hx⟩ ⟨t, ht⟩
  refine ⟨W, g, ho, hm, contMDiffOn_iff_contDiffOn.mp hg, ?_⟩
  rintro ⟨y, s⟩ ⟨⟨hy, hs⟩, hw⟩
  exact (onProduct_apply u ⟨y, hy⟩ ⟨s, hs⟩).trans (he _ _ hw)

end GlobalResolutions.Kernel.Bar.MCFunctions
