module

public import GlobalResolutions.FieldSimplexChange
public import GlobalResolutions.SplitSimplexGluing

@[expose] public section

/-!
# Gluing fields over different base families

Each local family carries its own base. Compare it on an overlap
by the base values and the real contractions of each positive
field. No prior global base map or identification of fibers is needed.
-/

open Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE.FieldSimplex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {P : Set X} {p q r : ℕ}
    {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Finite C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Projective C^∞⟮I, N; ℝ⟯ (G i)]
    {Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G))}

theorem ext {a b : FieldSimplex I N G Q P p}
    (hb : a.base = b.base)
    (hc : ∀ i l x t v, FiberForm.contract (a.fields i).val l x t v =
      FiberForm.contract (b.fields i).val l x t v) : a = b := by
  rcases a with ⟨σ, h, s, hs⟩
  rcases b with ⟨τ, k, u, hu⟩
  change σ = τ at hb
  subst τ
  have he : s = u := funext fun i => Subtype.ext (FiberForm.ext (hc i))
  subst u
  rfl

variable {ι : Type*} (W : ι → Set X) (ho : ∀ i, IsOpen (W i)) (hc : P ⊆ ⋃ i, W i)
    (s : ∀ i, FieldSimplex I N G Q (P ∩ W i) p)

include ho hc in
theorem gluing
    (he : ∀ i j, (s i).restrict (inter_subset_inter_right P (inter_subset_left (t := W j))) =
      (s j).restrict (inter_subset_inter_right P (inter_subset_right (s := W i)))) :
    ∃! a : FieldSimplex I N G Q P p, ∀ i, a.restrict (inter_subset_left (t := W i)) = s i := by
  have matchOn (i j : ι) :
      (s i).toSplit.restrict (inter_subset_inter_right P (inter_subset_left (t := W j))) =
      (s j).toSplit.restrict (inter_subset_inter_right P (inter_subset_right (s := W i))) := by
    rw [← toSplit_restrict, ← toSplit_restrict, he i j]
  obtain ⟨a, ha, hu⟩ :=
    SplitSimplex.gluing W ho hc (fun i => (s i).toSplit) matchOn
  let b := (equiv Q P p).symm a
  have hb : b.toSplit = a := (equiv Q P p).apply_symm_apply _
  refine ⟨b, fun i => toSplit_injective ?_, fun c h => toSplit_injective ?_⟩
  · rw [toSplit_restrict, hb, ha i]
  · rw [hb]
    apply hu
    intro i
    rw [← toSplit_restrict, h i]

include ho hc in
theorem gluing_of_contractions
    (hb : ∀ i j x (hx : x ∈ P) (hi : x ∈ W i) (hj : x ∈ W j),
      (s i).base ⟨x, hx, hi⟩ = (s j).base ⟨x, hx, hj⟩)
    (hf : ∀ i j x (hx : x ∈ P) (hi : x ∈ W i) (hj : x ∈ W j) k l t v,
      FiberForm.contract ((s i).fields k).val l ⟨x, hx, hi⟩ t v =
        FiberForm.contract ((s j).fields k).val l ⟨x, hx, hj⟩ t v) :
    ∃! a : FieldSimplex I N G Q P p, ∀ i, a.restrict (inter_subset_left (t := W i)) = s i := by
  refine gluing W ho hc s fun i j => ext ?_ ?_
  · exact funext fun y => hb i j y.val y.property.1 y.property.2.1 y.property.2.2
  · exact fun k l y t v => hf i j y.val y.property.1 y.property.2.1 y.property.2.2 k l t v

end GlobalResolutions.Kernel.CE.FieldSimplex
