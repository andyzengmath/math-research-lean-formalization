module

public import Submersion.Fiber.Plane
public import Submersion.Fiber.Transport

/-!
# Fiber dimension and ordinary smooth function modules

Merge the last two coordinates while treating all earlier ones
as parameters. Restricting scalars preserves linearity over the
original base. In the other direction, extend along a projection
and evaluate on its linear section.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Fiber

open Module Graph

variable {E P Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem linear_section (i : ℝ →L[ℝ] P) (r : P →L[ℝ] ℝ) (sec : ∀ x, r (i x) = x) :
    Summand (projection E ℝ) (projection E P) := by
  let I := (ContinuousLinearMap.id ℝ E).prodMap i
  let R := (ContinuousLinearMap.id ℝ E).prodMap r
  exact split_maps _ _ (pull R R.contDiff) (pull I I.contDiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun b ↦ Subtype.ext (funext fun z ↦ congrArg b.val (Prod.ext rfl (sec z.2))))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]

theorem merge_last (e : Q ≃L[ℝ] (P × Plane)) :
    Summand (projection E Q) (projection E (P × ℝ)) := by
  let f := (projection (E × P) Plane).comp (projection E P)
  let g := (projection (E × P) ℝ).comp (projection E P)
  let L := ((ContinuousLinearEquiv.refl ℝ E).prodCongr e).trans
    (ContinuousLinearEquiv.prodAssoc ℝ E P Plane).symm
  have left : Summand (projection E Q) f := change_source L (fun _ ↦ rfl)
  have middle : Summand f g := scalars plane_retract (projection E P)
  have right : Summand g (projection E (P × ℝ)) :=
    change_source (ContinuousLinearEquiv.prodAssoc ℝ E P ℝ) (fun _ ↦ rfl)
  exact compose left (compose middle right)

theorem to_line (n : ℕ) (dim : finrank ℝ P = n+1) :
    Summand (projection E P) (projection E ℝ) := by
  induction n generalizing P with
  | zero =>
    let e : P ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simpa using dim)
    exact change_source ((ContinuousLinearEquiv.refl ℝ E).prodCongr e) (fun _ ↦ rfl)
  | succ n ih =>
    let e : P ≃L[ℝ] (Coord n × Plane) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [dim, Coord, Plane, finrank_prod])
    exact compose (merge_last e) (ih (P := Coord n × ℝ) (by simp [Coord, finrank_prod]))

/-- Both linear retractions of the fiber comparison proposition.
`Graph.Summand.transfer` applies in either direction with the very same
columns in the base and the very same width. -/
theorem fiber_retractions (E P : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
    (dim : 1 ≤ finrank ℝ P) :
    Summand (projection E P) (projection E ℝ) ∧ Summand (projection E ℝ) (projection E P) := by
  obtain ⟨i,r,e⟩ := split_of_finrank_le (E := ℝ) (F := P) (by simpa using dim)
  exact ⟨to_line (finrank ℝ P - 1) (by omega), linear_section i r e⟩

theorem flat_iff (dim : 1 ≤ finrank ℝ P) : (projection E P).Flat ↔ (projection E ℝ).Flat := by
  obtain ⟨f,g⟩ := fiber_retractions E P dim
  exact ⟨g.flat, f.flat⟩

end Submersion.Fiber
