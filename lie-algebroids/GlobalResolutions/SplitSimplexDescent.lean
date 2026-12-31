module

public import GlobalResolutions.SplitSimplexGluing

@[expose] public section

/-!
# Substitutions of glued dg maps

The glued simplex on the source of a parameter map is characterized
by its restrictions to the inverse images. This also works on
parameter sets with boundary.
-/

open Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel

namespace Bar.SmoothParameter

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {P : Set X} {R : Set Y}
    {g : Y → X} (hg : SmoothParameter g R P)

include hg in
theorem preimage (V : Set X) : SmoothParameter g (R ∩ g ⁻¹' V) (P ∩ V) := by
  refine ⟨fun _ h => ⟨hg.maps h.1, h.2⟩, fun y hy => ?_⟩
  obtain ⟨U, G, ho, hU, hG, he⟩ := hg.smooth y hy.1
  exact ⟨U, G, ho, hU, hG, he.mono (inter_subset_inter_left U inter_subset_left)⟩

end Bar.SmoothParameter

namespace CE.SplitSimplex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {P : Set X} {p q r : ℕ}
    {E : ℕ → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (E i)]
    {Q : Differential (grading C^∞⟮I, N; ℝ⟯ E)}
    (a : SplitSimplex I N E Q P p)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {R : Set Y}
    {g : Y → X} (hg : SmoothParameter g R P)

theorem restrict_change (V : Set X) :
    (a.change hg).restrict (inter_subset_left (t := g ⁻¹' V)) =
      (a.restrict (inter_subset_left (t := V))).change (hg.preimage V) := by
  unfold restrict
  rw [← change_comp, ← change_comp]

variable {ι : Type*} (W : ι → Set X) (hc : P ⊆ ⋃ i, W i)
    (s : ∀ i, SplitSimplex I N E Q (P ∩ W i) p)
    (ha : ∀ i, a.restrict (inter_subset_left (t := W i)) = s i)

include hc ha in
theorem glued_change (b : SplitSimplex I N E Q R p) :
    b = a.change hg ↔ ∀ i,
      b.restrict (inter_subset_left (t := g ⁻¹' W i)) = (s i).change (hg.preimage (W i)) := by
  have h (i) : (a.change hg).restrict (inter_subset_left (t := g ⁻¹' W i)) =
      (s i).change (hg.preimage (W i)) := by
    rw [restrict_change, ha i]
  refine ⟨fun he => he.symm ▸ h, fun hb => ?_⟩
  have cover : R ⊆ ⋃ i, g ⁻¹' W i := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hc (hg.maps hy))
    exact mem_iUnion.mpr ⟨i, hi⟩
  exact ext_of_cover _ cover fun i => (hb i).trans (h i).symm

include hc ha in
theorem glued_pullback (τ : SimplexMap p q) (b : SplitSimplex I N E Q P q) :
    b = a.pullback τ ↔ ∀ i,
      b.restrict (inter_subset_left (t := W i)) = (s i).pullback τ := by
  have h (i) : (a.pullback τ).restrict (inter_subset_left (t := W i)) =
      (s i).pullback τ := by
    rw [restrict_pullback, ha i]
  exact ⟨fun he => he.symm ▸ h, fun hb => ext_of_cover W hc fun i => (hb i).trans (h i).symm⟩

end CE.SplitSimplex

end GlobalResolutions.Kernel
