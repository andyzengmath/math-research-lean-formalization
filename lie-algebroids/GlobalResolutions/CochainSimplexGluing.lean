module

public import GlobalResolutions.CochainSimplex
public import GlobalResolutions.MCJointGluing

/-!
# Gluing of simplices of a dg algebra

Let `𝓒` be a commutative dg algebra over the smooth functions on `N`, and let open sets `W i` cover
the set `P` of parameters. Simplices of `𝓒` over the sets `P ∩ W i` which agree on the intersections
are the restrictions of a unique simplex over `P`. So the simplices form a sheaf in the parameters.
Both parts of a simplex are glued separately: the base map by its values, and the homomorphism to
the forms along the simplex by the sheaf property of the coefficients of these forms. They are
compatible on the functions on `N` because this can be tested at the points of `P × Δ^p`.

The index set of the cover can be empty. In this case `P` is empty, and there is exactly one simplex
over `P`, even if `N` is empty.

## Main results

* `CochainSimplex.ext_of_cover`: a simplex is determined by its restrictions to an open cover.
* `CochainSimplex.gluing`: compatible simplices on an open cover glue.
* `CochainSimplex.existsUnique_of_eq_empty`: there is exactly one simplex over the empty set.
-/

@[expose] public section

open HolFol Set
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE.CochainSimplex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N] {I : ModelWithCorners ℝ F H}
  {C : Type*} [Ring C] [Algebra ℝ C] {𝓒 : Cdga ℝ C} {f : 𝓒.Functions C^∞⟮I, N; ℝ⟯}
  {P : Set X} {p : ℕ} {ι : Type*} (W : ι → Set X) (ho : ∀ i, IsOpen (W i)) (hc : P ⊆ ⋃ i, W i)

include hc in
/-- A simplex over `P` is determined by its restrictions to the sets `P ∩ W i`, if the sets `W i`
cover `P`. -/
theorem ext_of_cover {a b : CochainSimplex f P p}
    (he : ∀ i, a.restrict (inter_subset_left (t := W i)) =
      b.restrict (inter_subset_left (t := W i))) : a = b := by
  refine ext (funext fun x => ?_) (ScalarFamily.hom_ext_of_cover W hc fun i => congrArg map (he i))
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hc x.property)
  exact congrArg (fun s => s.base ⟨x.val, x.property, hi⟩) (he i)

include ho hc in
/-- **Gluing of simplices.** Let the open sets `W i` cover `P`. Simplices over the sets `P ∩ W i`
which agree over the sets `P ∩ (W i ∩ W j)` are the restrictions of a unique simplex over `P`. -/
theorem gluing (s : ∀ i, CochainSimplex f (P ∩ W i) p)
    (he : ∀ i j, (s i).restrict (inter_subset_inter_right P (inter_subset_left (t := W j))) =
      (s j).restrict (inter_subset_inter_right P (inter_subset_right (s := W i)))) :
    ∃! a : CochainSimplex f P p, ∀ i, a.restrict (inter_subset_left (t := W i)) = s i := by
  obtain ⟨τ, ⟨hτ, hb⟩, -⟩ := Joint.gluing W ho hc (fun i => (s i).base) (fun i => (s i).joint)
    fun i j x hx hi hj => congrArg (fun a => a.base ⟨x, hx, hi, hj⟩) (he i j)
  obtain ⟨Φ, hΦ, -⟩ := ScalarFamily.existsUnique_hom_of_cover W ho hc (fun i => (s i).map)
    fun i j => congrArg map (he i j)
  have hf : ∀ b, Φ.toAlgHom (f.toAlgHom b) = (functions hτ).hom b := by
    refine (map_functions_iff hτ Φ).mpr fun b x t => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hc x.property)
    let y : ↥(P ∩ W i) := ⟨x.val, x.property, hi⟩
    have h := congrArg (fun φ => (ScalarFamily.point y t).hom (φ.toAlgHom (f.toAlgHom b))) (hΦ i)
    exact h.trans (((s i).point_map_functions b y t).trans
      (congrArg b (congrFun (congrFun (hb i) y) t).symm))
  have ha (i) : restrict ⟨τ, hτ, Φ, hf⟩ (inter_subset_left (t := W i)) = s i := ext (hb i) (hΦ i)
  exact ⟨_, ha, fun _ hb => ext_of_cover W hc fun i => (hb i).trans (ha i).symm⟩

/-- There is exactly one simplex over the empty set of parameters. -/
theorem existsUnique_of_eq_empty (h : P = ∅) : ∃! _ : CochainSimplex f P p, True := by
  let W : Empty → Set X := isEmptyElim
  have hW : P ⊆ ⋃ i, W i := h ▸ empty_subset _
  simpa using gluing (f := f) (p := p) W (fun i => isEmptyElim i) hW (fun i => isEmptyElim i)
    fun i => isEmptyElim i

end GlobalResolutions.Kernel.CE.CochainSimplex
