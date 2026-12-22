module

public import Submersion.Planar
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The obstruction in higher-dimensional products

A split linear inclusion of the plane in the base and of the line in the fiber
lifts the entire row and column. Restricting any putative finite presentation
recovers a presentation in the original product. This argument proves the
negative part of the dimension threshold without a polynomial model.
-/

@[expose] public section

noncomputable section

open Module Filter Topology
open scoped ContDiff

namespace Submersion

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A pointed change of coordinates induces a map on smooth germs at zero. -/
def pullZero (u : E → F) (hu : ContDiff ℝ ∞ u) (h0 : u 0 = 0) :
    SmoothGerm (𝓝 (0 : F)) →+* SmoothGerm (𝓝 (0 : E)) :=
  germPull u hu (h0 ▸ hu.continuous.tendsto 0)

@[simp]
theorem pullZero_germ (u : E → F) (hu : ContDiff ℝ ∞ u) (h0 : u 0 = 0) (f : Smooth F) :
    pullZero u hu h0 (germ _ f) = germ _ (pull u hu f) := rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem split_of_finrank_le (dim : finrank ℝ E ≤ finrank ℝ F) :
    ∃ (i : E →L[ℝ] F) (r : F →L[ℝ] E), ∀ z, r (i z) = z := by
  obtain ⟨i, hi⟩ := finrank_le_iff_exists_linearMap.mp dim
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨i.toContinuousLinearMap, r.toContinuousLinearMap, fun z ↦ LinearMap.congr_fun hr z⟩

/-- Arbitrary normed models of the indicated dimensions, including the Euclidean
coordinate projection with any finite positive number of fiber variables. -/
theorem projection_obstruction (base : 2 ≤ finrank ℝ E) (fiber : 1 ≤ finrank ℝ F) :
    Obstruction (projection E F) 2 ∧ Obstruction (pointProjection E F) 2 := by
  obtain ⟨i, r, left⟩ := split_of_finrank_le (E := Planar.Plane) (F := E)
    (by simpa [Planar.Plane, finrank_prod] using base)
  obtain ⟨j, s, right⟩ := split_of_finrank_le (E := ℝ) (F := F) (by simpa using fiber)
  let I := i.prodMap j
  let R := r.prodMap s
  have both (z : Planar.Space) : R (I z) = z :=
    Prod.ext (left z.1) (right z.2)
  have l (a : Smooth Planar.Plane) : pull i i.contDiff (pull r r.contDiff a) = a := by
    apply Subtype.ext
    funext z
    exact congrArg a.val (left z)
  have t (b : Smooth Planar.Space) : pull I I.contDiff (pull R R.contDiff b) = b := by
    apply Subtype.ext
    funext z
    exact congrArg b.val (both z)
  refine ⟨Planar.planar_projection.1.retract
    (pull r r.contDiff) (pull R R.contDiff) (pull i i.contDiff) (pull I I.contDiff)
    (fun _ ↦ rfl) (fun _ ↦ rfl) l t, ?_⟩
  apply Planar.planar_projection.2.1.retract
    (pullZero r r.contDiff r.map_zero) (pullZero R R.contDiff R.map_zero)
    (pullZero i i.contDiff i.map_zero) (pullZero I I.contDiff I.map_zero)
  · intro a
    obtain ⟨a, rfl⟩ := germ_surjective _ a
    rfl
  · intro a
    obtain ⟨a, rfl⟩ := germ_surjective _ a
    rfl
  · intro a
    obtain ⟨a, rfl⟩ := germ_surjective _ a
    rw [pullZero_germ, pullZero_germ, l]
  · intro b
    obtain ⟨b, rfl⟩ := germ_surjective _ b
    rw [pullZero_germ, pullZero_germ, t]

abbrev Coord (d : ℕ) := Fin d → ℝ

theorem coordinate_nonflat {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) :
    ¬ (projection (Coord m) (Coord r)).Flat ∧ ¬ (pointProjection (Coord m) (Coord r)).Flat := by
  have h := projection_obstruction (E := Coord m) (F := Coord r)
    (by simpa [Coord] using hm) (by simpa [Coord] using hr)
  exact ⟨h.1.not_flat, h.2.not_flat⟩

end Submersion
