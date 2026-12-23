import Hopf.PlaneHessian

/-!
# Tangent two-planes and frames of the sphere product

Forgetting the ordered generators of a frame gives the tangent plane. The common
great-circle condition descends to these subspaces.
-/

noncomputable section

namespace Hopf.Ambient.Cheeger.Parametric

open Deformation

/-- An unoriented tangent two-plane at a point of the sphere product. -/
@[ext] structure Plane where
  p : E
  W : Submodule ℝ E
  hp : unitSphereProduct p
  tangent : ∀ u ∈ W, tangentAt p u
  dim : Module.finrank ℝ W = 2

private theorem tangent_span {p u v w : E} (hu : tangentAt p u) (hv : tangentAt p v)
    (hw : w ∈ Submodule.span ℝ {u, v}) : tangentAt p w := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw
  change tangentAt p (add6 (scale6 a u) (scale6 b v))
  simp [tangentAt, add6, scale6, dot_add_right, dot_scale_right, hu.1, hu.2, hv.1, hv.2]

private theorem generators_independent (x : Frame ℝ) : LinearIndependent ℝ ![x.u, x.v] :=
  LinearIndependent.pair_iff.mpr x.independent

/-- The subspace spanned by the two generators at the frame's base point. -/
def plane (x : Frame ℝ) : Plane where
  p := x.p
  W := Submodule.span ℝ {x.u, x.v}
  hp := x.hp
  tangent := fun _ hw ↦ tangent_span x.hu x.hv hw
  dim := by
    rw [← Matrix.range_cons_cons_empty x.u x.v ![], finrank_span_eq_card (generators_independent x)]
    exact Fintype.card_fin 2

theorem generators_mem (x : Frame ℝ) : x.u ∈ (plane x).W ∧ x.v ∈ (plane x).W :=
  Set.pair_subset_iff.mp Submodule.subset_span

theorem plane_eq_of_mem {x : Frame ℝ} {P : Plane} (hp : x.p = P.p)
    (hu : x.u ∈ P.W) (hv : x.v ∈ P.W) : plane x = P := by
  apply Plane.ext hp
  exact Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨hu, hv⟩))
    ((plane x).dim.trans P.dim.symm)

theorem plane_surjective : Function.Surjective plane := by
  intro P
  let B := Module.finBasisOfFinrankEq ℝ P.W P.dim
  have hB : LinearIndependent ℝ ![B 0, B 1] := by
    have e : ![B 0, B 1] = ⇑B := by funext i; fin_cases i <;> rfl
    rw [e]
    exact B.linearIndependent
  let x : Frame ℝ := ⟨P.p, B 0, B 1, P.hp, P.tangent _ (B 0).property, P.tangent _ (B 1).property,
    fun _ _ h ↦ hB.eq_zero_of_pair (Subtype.ext h)⟩
  exact ⟨x, plane_eq_of_mem rfl (B 0).property (B 1).property⟩

theorem plane_eq_iff {x y : Frame ℝ} : plane x = plane y ↔ Deformation.SamePlane x y := by
  constructor
  · intro h
    obtain ⟨hu, hv⟩ := h ▸ generators_mem x
    obtain ⟨a, b, e⟩ := Submodule.mem_span_pair.mp hu
    obtain ⟨c, d, f⟩ := Submodule.mem_span_pair.mp hv
    refine ⟨congrArg Plane.p h, a, b, c, d, ?_, e.symm, f.symm⟩
    have hi := generators_independent x
    rw [← e, ← f] at hi
    exact sub_ne_zero.mpr ((LinearIndependent.pair_add_smul_add_smul_iff a b c d).mp hi).2
  · rintro ⟨hp, a, b, c, d, _, e, f⟩
    exact plane_eq_of_mem hp (Submodule.mem_span_pair.mpr ⟨a, b, e.symm⟩)
      (Submodule.mem_span_pair.mpr ⟨c, d, f.symm⟩)

/-- One common unit normal aligns the base point and the entire tangent plane. -/
def Flat (P : Plane) : Prop :=
  ∃ m : Vec, dot m m = 1 ∧ aligned m P.p ∧ ∀ u ∈ P.W, aligned m u

theorem flat_iff (x : Frame ℝ) : Flat (plane x) ↔ OnTorus x := by
  constructor
  · rintro ⟨m, hm, hp, hw⟩
    exact ⟨m, hm, hp, hw _ (generators_mem x).1, hw _ (generators_mem x).2⟩
  · rintro ⟨m, hm, hp, hu, hv⟩
    exact ⟨m, hm, hp, fun _ hw ↦ tangent_span (p := (m, m)) hu hv hw⟩

end Hopf.Ambient.Cheeger.Parametric
