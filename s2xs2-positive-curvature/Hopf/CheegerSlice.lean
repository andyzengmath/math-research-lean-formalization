import Hopf.PlaneTangent

/-!
# Linear slices for ordered frames

A calibrated pair of functionals reads off the four changes of basis. Its four rows
select a unique velocity representing each tangent vector to the plane.
-/

noncomputable section

namespace Hopf.Ambient.Cheeger.Parametric

open Deformation

abbrev Probe := E →L[ℝ] ℝ × ℝ

def calibrates (L : Probe) (z : Frame ℝ) : Prop :=
  L z.u = (1, 0) ∧ L z.v = (0, 1)

theorem exists_probe (z : Frame ℝ) : ∃ L : Probe, calibrates L z := by
  let I : ℝ →ₗ[ℝ] ℝ := LinearMap.id
  let f := (I.smulRight z.u).coprod (I.smulRight z.v)
  have hi : LinearMap.ker f = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x h
    obtain ⟨hu, hv⟩ := z.independent x.1 x.2 h
    exact Prod.ext hu hv
  refine ⟨f.leftInverse.toContinuousLinearMap, ?_, ?_⟩
  · simpa [f, I] using LinearMap.leftInverse_apply_of_inj hi (1, 0)
  · simpa [f, I] using LinearMap.leftInverse_apply_of_inj hi (0, 1)

def rows (L : Probe) : Columns →L[ℝ] Four :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ ((L q.2.1).1, (L q.2.1).2, L q.2.2)
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp }

theorem rows_apply (L : Probe) (q : Columns) :
    rows L q = ((L q.2.1).1, (L q.2.1).2, (L q.2.2).1, (L q.2.2).2) := rfl

theorem rows_basis {L : Probe} {z : Frame ℝ} (h : calibrates L z) (a : Four) :
    rows L (basisRate z a) = a := by
  simp [rows_apply, basisRate, h.1, h.2]

theorem frame_kernel (z : Frame ℝ) :
    LinearMap.ker (fderiv ℝ sphereEquations (columns z)).toLinearMap = frameSpace z := by
  rw [frameSpace_eq_kernel]
  apply congrArg LinearMap.ker
  exact LinearMap.ext (sphereEquations_fderiv (columns z))

theorem slice_surjective {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Columns →L[ℝ] X} {z : Frame ℝ} {L : Probe} (h : calibrates L z)
    (hs : Function.Surjective D) (hn : ∀ a, D (basisRate z a) = 0) :
    Function.Surjective (D.prod (rows L)) := by
  rintro ⟨x, a⟩
  obtain ⟨q, hq⟩ := hs x
  refine ⟨q + basisRate z (a - rows L q), Prod.ext ?_ ?_⟩
  · change D (_ + _) = x
    rw [map_add, hn, add_zero, hq]
  · change rows L (_ + _) = a
    rw [map_add, rows_basis h, add_sub_cancel]

theorem basis_disjoint_rows {L : Probe} {z : Frame ℝ} (h : calibrates L z) :
    Disjoint (LinearMap.range (basisRate z)) (LinearMap.ker (rows L).toLinearMap) := by
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨a, rfl⟩ ha
  have he : a = 0 := (rows_basis h a).symm.trans (LinearMap.mem_ker.mp ha)
  rw [he, map_zero]

theorem slice_velocity {L : Probe} {z : Frame ℝ} (h : calibrates L z) (u : PlaneTangent z) :
    ∃! w : frameSpace z, rows L w.val = 0 ∧ (basisDirections z).mkQ w = u := by
  obtain ⟨v, hv⟩ := (basisDirections z).mkQ_surjective u
  let a := rows L v.val
  let w : frameSpace z := ⟨v.val - basisRate z a, (frameSpace z).sub_mem v.2 (basisRate_mem z a)⟩
  have hw : rows L w.val = 0 := by
    change rows L (_ - _) = 0
    rw [map_sub, rows_basis h, sub_self]
  have hc : (basisDirections z).mkQ w = u := by
    rw [← hv, eq_comm, plane_class_eq]
    exact ⟨a, sub_sub_cancel _ _⟩
  refine ⟨w, ⟨hw, hc⟩, ?_⟩
  rintro y ⟨hy, hq⟩
  obtain ⟨b, hb⟩ := (plane_class_eq y w).mp (hq.trans hc.symm)
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp (basis_disjoint_rows h)
  · exact ⟨b, hb.symm⟩
  · change rows L (_ - _) = 0
    rw [map_sub, hy, hw, sub_self]

end Hopf.Ambient.Cheeger.Parametric
