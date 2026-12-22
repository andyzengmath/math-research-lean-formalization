module

public import Submersion.Interval.Germs
public import Submersion.Euclidean
public import Submersion.Stalk

/-!
# Dimension threshold for coordinate pullbacks

The negative assertions come from the planar obstruction. A line contains
a split copy of every real vector space of dimension at most one. A separate
argument over the scalar field handles dimension zero unconditionally.
-/

@[expose] public section

noncomputable section

open Module Set Filter Topology Metric Function
open scoped ContDiff

namespace Submersion.Interval

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A zero-dimensional fiber gives an isomorphism. -/
theorem zero_fiber [Subsingleton P] : (projection E P).Flat := by
  apply RingHom.Flat.of_bijective
  constructor
  · intro a b eq
    exact Subtype.ext (funext fun x ↦ congrArg (fun u : Smooth (E × P) ↦ u.val (x,0)) eq)
  · intro g
    refine ⟨pull (fun x : E ↦ (x, (0 : P))) (contDiff_id.prodMk contDiff_const) g, ?_⟩
    apply Subtype.ext
    funext z
    change g.val (z.1, 0) = g.val z
    rw [Subsingleton.elim (0 : P) z.2]

/-- The smooth ring of a point is the scalar field. -/
theorem zero_base [Subsingleton E] : (projection E P).Flat := by
  let e : Smooth E →+* ℝ := (Pi.evalRingHom (fun _ : E ↦ ℝ) 0).comp (smoothRing E).subtype
  have bij : Bijective e := by
    constructor
    · intro f g eq
      apply Subtype.ext
      funext x
      rw [Subsingleton.elim x 0]
      exact eq
    · exact fun r ↦ ⟨⟨fun _ ↦ r, show ContDiff ℝ ∞ (fun _ : E ↦ r) from contDiff_const⟩, rfl⟩
  let i := RingEquiv.ofBijective e bij
  let φ := (projection E P).comp i.symm.toRingHom
  have h : φ.Flat := by
    let _ := φ.toAlgebra
    exact (RingHom.flat_algebraMap_iff (R := ℝ) (S := Smooth (E × P))).mpr
      Module.Flat.of_projective
  have comp : φ.comp e = projection E P := by
    apply RingHom.ext
    intro x
    exact congrArg (projection E P) (i.symm_apply_apply x)
  rw [← comp]
  exact (RingHom.Flat.of_bijective bij).comp h

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]

/-- Contraposition of the cutoff argument for finite witnesses. -/
theorem point_of_global (h : (projection E P).Flat) : (pointProjection E P).Flat := by
  by_contra bad
  obtain ⟨q, obs⟩ := (not_flat_iff _).mp bad
  have cut (U : Set (E × P)) (hu : U ∈ 𝓝 0) :
      ∃ χ : Smooth (E × P), χ.val =ᶠ[𝓝 0] 1 ∧ support χ.val ⊆ U := by
    obtain ⟨ε, he, sub⟩ := Metric.mem_nhds_iff.mp hu
    let χ : ContDiffBump (0 : E × P) := ⟨ε/2, ε, half_pos he, half_lt_self he⟩
    exact ⟨⟨χ, χ.contDiff⟩, χ.eventuallyEq_one, by
      change support ⇑χ ⊆ U
      rw [χ.support_eq]
      exact sub⟩
  exact (Stalk.global_of_stalk (smoothRing (E × P)) 0 (smoothRing E) 0
    (projection E P) (pointProjection E P) (fun _ ↦ rfl) cut obs).not_flat h

/-- Theorem 1 with zero parameter dimension. -/
theorem trivial_parameters [Subsingleton P] : IntervalFlatness P :=
  ⟨fun I Y _ _ _ _ ↦ one_parameter_flat I Y, point_of_global zero_fiber⟩

omit [FiniteDimensional ℝ P] in
theorem small_base_of_line (line : (projection ℝ P).Flat) (dim : finrank ℝ E ≤ 1) :
    (projection E P).Flat := by
  obtain ⟨i, r, left⟩ := split_of_finrank_le (E := E) (F := ℝ) (by simpa using dim)
  let I := i.prodMap (ContinuousLinearMap.id ℝ P)
  let R := r.prodMap (ContinuousLinearMap.id ℝ P)
  by_contra bad
  obtain ⟨q, obs⟩ := (not_flat_iff _).mp bad
  refine Obstruction.not_flat (q := q) ?_ line
  apply obs.retract (pull r r.contDiff) (pull R R.contDiff) (pull i i.contDiff) (pull I I.contDiff)
  · intro a
    rfl
  · intro a
    rfl
  · intro a
    exact Subtype.ext (funext fun x ↦ congrArg a.val (left x))
  · intro b
    exact Subtype.ext (funext fun z ↦ congrArg b.val (Prod.ext (left z.1) rfl))

theorem threshold_of_line (line : (projection ℝ P).Flat) (fiber : 1 ≤ finrank ℝ P) :
    ((projection E P).Flat ↔ finrank ℝ E ≤ 1) ∧
    ((pointProjection E P).Flat ↔ finrank ℝ E ≤ 1) := by
  rcases le_or_gt (finrank ℝ E) 1 with low | high
  · have h := small_base_of_line line low
    exact ⟨iff_of_true h low, iff_of_true (point_of_global h) low⟩
  · obtain ⟨g, s⟩ := projection_obstruction (E := E) (F := P) high fiber
    exact ⟨iff_of_false g.not_flat high.not_ge, iff_of_false s.not_flat high.not_ge⟩

theorem coordinate_threshold {m r : ℕ} (hr : 1 ≤ r) (lift : RelationLifting (Coord r)) :
    ((projection (Coord m) (Coord r)).Flat ↔ m ≤ 1) ∧
    ((pointProjection (Coord m) (Coord r)).Flat ↔ m ≤ 1) := by
  simpa [Coord] using threshold_of_line (E := Coord m) lift.line (by simpa [Coord] using hr)

end Submersion.Interval
