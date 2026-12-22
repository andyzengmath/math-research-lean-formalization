module

public import Submersion.Relations
public import Submersion.Smooth
public import Submersion.Planar.Frames

/-!
# Nonflatness of the planar coordinate projection

Theorem 1 of `papers/planar-projection.tex`. A single smooth row and joint column
work for all three maps. The statement `Obstruction.tensor` gives the element
of the kernel of multiplication in the ordinary ideal tensor product.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace Submersion

/-- Evaluation of a smooth function, as a ring map. -/
def eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) : Smooth E →+* ℝ where
  toFun f := f.val x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

namespace Planar

def Model.a (M : Model) : Fin 2 → Smooth Plane :=
  ![⟨fun p ↦ (M.row p).1, M.smooth_row.fst⟩, -⟨fun p ↦ (M.row p).2, M.smooth_row.snd⟩]

def Model.b (M : Model) : Fin 2 → Smooth Space :=
  ![⟨fun x ↦ (M.col x).1, M.smooth_col.fst⟩, ⟨fun x ↦ (M.col x).2, M.smooth_col.snd⟩]

theorem Model.eq_zero (M : Model) :
    (∑ i, projection Plane ℝ (M.a i) * M.b i) = 0 := by
  rw [Fin.sum_univ_two]
  apply Subtype.ext
  funext x
  change (M.row x.1).1 * (M.col x).1 + -(M.row x.1).2 * (M.col x).2 = 0
  rw [neg_mul, M.relation, add_neg_cancel]

/-- Specialization to a point is made only after choosing representatives for the
finitely many equations. No evaluation of an individual point germ off the origin occurs. -/
theorem Model.no_germ_frame (M : Model) {k : Filter Space}
    (ht : Tendsto Prod.fst k (𝓝 (0 : Plane))) (hk : 𝓝 (0 : Space) ≤ k) :
    ¬ Factors (germPull Prod.fst contDiff_fst ht)
      (germ (𝓝 0) ∘ M.a) (germ k ∘ M.b) := by
  rintro ⟨n, C, H, factors, rels⟩
  choose c hc using fun i j ↦ germ_surjective _ (C i j)
  choose h hh using fun j ↦ germ_surjective _ (H j)
  have rel (j : Fin n) : germ (𝓝 (0 : Plane)) (M.a 0 * c 0 j + M.a 1 * c 1 j) =
      germ (𝓝 (0 : Plane)) 0 := by
    simpa only [Fin.sum_univ_two, Function.comp_apply, map_add, map_mul, map_zero, hc]
      using rels j
  have fac : germ k (M.b 1) = germ k (∑ j, projection Plane ℝ (c 1 j) * h j) := by
    simpa only [map_sum, map_mul, hh, Function.comp_apply, ← hc, germPull_germ, projection]
      using factors 1
  apply M.no_frame (fun j ↦ (c 0 j).val) (fun j ↦ (c 1 j).val) (fun j ↦ (h j).val)
    (fun j ↦ (c 0 j).property) (fun j ↦ (c 1 j).property) (fun j ↦ (h j).property)
  · refine eventually_all.mpr fun j ↦ ?_
    filter_upwards [germ_eq.mp (rel j)] with p hp
    change (M.row p).1 * (c 0 j).val p + -(M.row p).2 * (c 1 j).val p = 0 at hp
    rwa [neg_mul, ← sub_eq_add_neg, sub_eq_zero] at hp
  · filter_upwards [(germ_eq.mp fac).filter_mono hk] with x hx
    exact hx.trans (map_sum (eval x) (fun j ↦ projection Plane ℝ (c 1 j) * h j) Finset.univ)

theorem Model.germ_obstruction (M : Model) {k : Filter Space}
    (ht : Tendsto Prod.fst k (𝓝 (0 : Plane))) (hk : 𝓝 (0 : Space) ≤ k) :
    Obstruction (germPull Prod.fst contDiff_fst ht) 2 := by
  refine ⟨_, _, ?_, M.no_germ_frame ht hk⟩
  simpa only [Function.comp_apply, germPull_germ, map_sum, map_mul, map_zero, projection]
    using congrArg (germ k) M.eq_zero

/-- The two-generator obstruction for each of the three ordinary ring homomorphisms. -/
theorem planar_projection :
    Obstruction (projection Plane ℝ) 2 ∧
    Obstruction (pointProjection Plane ℝ) 2 ∧
    Obstruction (fiberProjection Plane ℝ) 2 := by
  obtain ⟨M⟩ := model_exists
  have ht : Tendsto Prod.fst (𝓝 (0 : Space)) (𝓝 (0 : Plane)) := continuous_fst.continuousAt
  refine ⟨⟨M.a, M.b, M.eq_zero, fun h ↦ M.no_germ_frame ht le_rfl ?_⟩,
    M.germ_obstruction ht le_rfl,
    M.germ_obstruction tendsto_comap (tendsto_iff_comap.mp ht)⟩
  exact h.map (germ (𝓝 0)) (germ (𝓝 0)) (fun _ ↦ rfl)

theorem nonflat :
    ¬ (projection Plane ℝ).Flat ∧ ¬ (pointProjection Plane ℝ).Flat ∧
      ¬ (fiberProjection Plane ℝ).Flat :=
  ⟨planar_projection.1.not_flat, planar_projection.2.1.not_flat,
    planar_projection.2.2.not_flat⟩

end Planar
end Submersion
