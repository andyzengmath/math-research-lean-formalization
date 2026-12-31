module

public import GlobalResolutions.SplitSimplexChange
public import GlobalResolutions.MCJointGluing
public import GlobalResolutions.ScalarFamilyMapGluing

@[expose] public section

/-!
# Descent with a varying base map

The base maps and the full scalar maps glue independently. Their
compatibility on functions follows pointwise from that of the patches.
-/

open Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE.SplitSimplex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {P : Set X} {p q r : ℕ}
    {E : ℕ → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (E i)]
    {Q : Differential (grading C^∞⟮I, N; ℝ⟯ E)}
    {ι : Type*} (W : ι → Set X) (ho : ∀ i, IsOpen (W i)) (hc : P ⊆ ⋃ i, W i)

include hc in
theorem ext_of_cover {a b : SplitSimplex I N E Q P p}
    (he : ∀ i, a.restrict (inter_subset_left (t := W i)) =
      b.restrict (inter_subset_left (t := W i))) : a = b := by
  apply ext
  · funext x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hc x.property)
    exact congrArg (fun s => s.base ⟨x.val, x.property, hi⟩) (he i)
  · exact ScalarFamily.scalarMap_ext_of_restrict W hc fun i => congrArg map (he i)

variable (s : ∀ i, SplitSimplex I N E Q (P ∩ W i) p)

include hc in
theorem unique_of_restrict (a : SplitSimplex I N E Q P p)
    (ha : ∀ i, a.restrict (inter_subset_left (t := W i)) = s i) :
    ∃! b : SplitSimplex I N E Q P p,
      ∀ i, b.restrict (inter_subset_left (t := W i)) = s i :=
  ⟨a, ha, fun _ hb => ext_of_cover W hc fun i => (hb i).trans (ha i).symm⟩

include ho hc in
theorem gluing_of_slices
    (hb : ∀ i j x (hx : x ∈ P) (hi : x ∈ W i) (hj : x ∈ W j),
      (s i).base ⟨x, hx, hi⟩ = (s j).base ⟨x, hx, hj⟩)
    (hm : ∀ i j x (hx : x ∈ P) (hi : x ∈ W i) (hj : x ∈ W j) z,
      ScalarFamily.atParam (P := P ∩ W i) ⟨x, hx, hi⟩ p ((s i).map.hom z) =
        ScalarFamily.atParam (P := P ∩ W j) ⟨x, hx, hj⟩ p ((s j).map.hom z)) :
    ∃! a : SplitSimplex I N E Q P p, ∀ i, a.restrict (inter_subset_left (t := W i)) = s i := by
  obtain ⟨τ, ⟨ht, hb'⟩, _⟩ :=
    Joint.gluing W ho hc (fun i => (s i).base) (fun i => (s i).joint) hb
  obtain ⟨Φ, ⟨hd, hm'⟩, _⟩ := ScalarFamily.scalarMap_gluing_commutes P W ho hc
    (fun i => (s i).map) hm Q (fun i => (s i).commutes)
  have hf : Φ.comp (inclusion C^∞⟮I, N; ℝ⟯ E) = functions ht := by
    apply (coeff_iff ht Φ).mpr
    intro f x t
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hc x.property)
    let y : ↥(P ∩ W i) := ⟨x.val, x.property, hi⟩
    let z := algebraMap C^∞⟮I, N; ℝ⟯ (Split C^∞⟮I, N; ℝ⟯ E) f
    have eq := congrArg (fun u => (ScalarFamily.point y t).hom (u.hom z)) (hm' i)
    exact eq.trans (((s i).on_functions f y t).trans
      (congrArg f (congrFun (congrFun (hb' i) y) t).symm))
  exact unique_of_restrict W hc s ⟨τ, ht, Φ, hf, hd⟩ fun i => ext (hb' i) (hm' i)

include ho hc in
theorem gluing
    (he : ∀ i j, (s i).restrict (inter_subset_inter_right P (inter_subset_left (t := W j))) =
      (s j).restrict (inter_subset_inter_right P (inter_subset_right (s := W i)))) :
    ∃! a : SplitSimplex I N E Q P p, ∀ i, a.restrict (inter_subset_left (t := W i)) = s i := by
  apply gluing_of_slices W ho hc s
  · intro i j x hx hi hj
    exact congrArg (fun a => a.base ⟨x, hx, hi, hj⟩) (he i j)
  · intro i j x hx hi hj z
    let y : ↥(P ∩ (W i ∩ W j)) := ⟨x, hx, hi, hj⟩
    exact congrArg (fun a => ScalarFamily.atParam y p (a.map.hom z)) (he i j)

theorem empty (h : P = ∅) : ∃! _ : SplitSimplex I N E Q P p, True := by
  let W : Empty → Set X := isEmptyElim
  have cover : P ⊆ ⋃ i, W i := h ▸ empty_subset _
  simpa using gluing (I := I) (N := N) (E := E) (Q := Q) (p := p)
    W (fun i => isEmptyElim i) cover (fun i => isEmptyElim i) (fun i => isEmptyElim i)

end GlobalResolutions.Kernel.CE.SplitSimplex
