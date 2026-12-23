import Hopf.CheegerCoordinates

/-!
# A rank-one shear of the unoriented plane bundle

The shear acts on both generators at their common base point. Its inverse uses
the base-dependent parameter of the inverse linear shear.
-/

noncomputable section
namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric

theorem shearDen_ne {r : ℝ} (hr : |r| < 1) (x : Frame ℝ) :
    1 - r * lam x.p (L x.p) ≠ 0 :=
  (shear_den_pos x.p x.hp r (abs_lt.mp hr).1 (abs_lt.mp hr).2).ne'

theorem inverseShearDen_ne {r : ℝ} (hr : |r| < 1) (x : Frame ℝ) :
    1 - inverseParam x.p r * lam x.p (L x.p) ≠ 0 := by
  have hd := shearDen_ne hr x
  unfold inverseParam
  intro h
  field_simp [hd] at h
  linarith

/-- Shear the generators using a coefficient depending on the base point. -/
def planeShearBy (s : E → ℝ) (P : Plane) : Plane :=
  let x := representative P
  plane (phi (s x.p) x)

theorem planeShearBy_frame (s : E → ℝ)
    (hs : ∀ x : Frame ℝ, 1 - s x.p * lam x.p (L x.p) ≠ 0) (x : Frame ℝ) :
    planeShearBy s (plane x) = plane (phi (s x.p) x) := by
  let y := representative (plane x)
  obtain ⟨hp, a, b, c, d, hd, hu, hv⟩ := plane_eq_iff.mp (plane_rep (plane x))
  obtain ⟨px, ux, vx⟩ := phi_spec_of_ne (s x.p) x (hs x)
  obtain ⟨py, uy, vy⟩ := phi_spec_of_ne (s y.p) y (hs y)
  change plane (phi (s y.p) y) = _
  apply plane_eq_iff.mpr
  refine ⟨py.trans (hp.trans px.symm), a, b, c, d, hd, ?_, ?_⟩
  · rw [uy, ux, vx, show y.p = x.p from hp, show y.u = _ from hu]
    exact shear_combination x.p (s x.p) a b x.u x.v
  · rw [vy, ux, vx, show y.p = x.p from hp, show y.v = _ from hv]
    exact shear_combination x.p (s x.p) c d x.u x.v

/-- Apply the rank-one shear to a tangent plane at its own base point. -/
def planeShear (r : ℝ) : Plane → Plane := planeShearBy (fun _ ↦ r)

/-- Apply the inverse shear with its base-point-dependent parameter. -/
def planeUnshear (r : ℝ) : Plane → Plane := planeShearBy (fun p ↦ inverseParam p r)

theorem planeShear_frame {r : ℝ} (hr : |r| < 1) (x : Frame ℝ) :
    planeShear r (plane x) = plane (phi r x) :=
  planeShearBy_frame (fun _ ↦ r) (shearDen_ne hr) x

theorem planeShear_base {r : ℝ} (hr : |r| < 1) (P : Plane) : (planeShear r P).p = P.p := by
  obtain ⟨x, rfl⟩ := plane_surjective P
  rw [planeShear_frame hr]
  exact (phi_spec_of_ne r x (shearDen_ne hr x)).1

/-- The image subspace contains exactly the shears of vectors in the original plane. -/
theorem shear_mem_planeShear_iff {r : ℝ} (hr : |r| < 1) (P : Plane) (w : E) :
    shear P.p r w ∈ (planeShear r P).W ↔ w ∈ P.W := by
  obtain ⟨x, rfl⟩ := plane_surjective P
  rw [planeShear_frame hr]
  change shear x.p r w ∈ Submodule.span ℝ {(phi r x).u, (phi r x).v} ↔
    w ∈ Submodule.span ℝ {x.u, x.v}
  obtain ⟨_, hu, hv⟩ := phi_spec_of_ne r x (shearDen_ne hr x)
  rw [hu, hv, Submodule.mem_span_pair, Submodule.mem_span_pair]
  exact shear_span_iff x.p r (shearDen_ne hr x) x.u x.v w

theorem planeUnshear_frame {r : ℝ} (hr : |r| < 1) (x : Frame ℝ) :
    planeUnshear r (plane x) = plane (phi (inverseParam x.p r) x) :=
  planeShearBy_frame (fun p ↦ inverseParam p r) (inverseShearDen_ne hr) x

/-- The shear equivalence on unoriented planes, with explicit inverse at each base point. -/
def planeShearEquiv (r : ℝ) (hr : |r| < 1) : Plane ≃ Plane where
  toFun := planeShear r
  invFun := planeUnshear r
  left_inv P := by
    obtain ⟨x, rfl⟩ := plane_surjective P
    rw [planeShear_frame hr, planeUnshear_frame hr]
    apply congrArg plane
    obtain ⟨hp, hu, hv⟩ := phi_spec_of_ne r x (shearDen_ne hr x)
    obtain ⟨ep, eu, ev⟩ := phi_spec_of_ne _ _ (inverseShearDen_ne hr (phi r x))
    apply Frame.ext (ep.trans hp)
    · rw [eu, hp, hu, shear_inverse _ _ (shearDen_ne hr x)]
    · rw [ev, hp, hv, shear_inverse _ _ (shearDen_ne hr x)]
  right_inv P := by
    obtain ⟨x, rfl⟩ := plane_surjective P
    rw [planeUnshear_frame hr, planeShear_frame hr]
    apply congrArg plane
    obtain ⟨hp, hu, hv⟩ := phi_spec_of_ne _ _ (inverseShearDen_ne hr x)
    obtain ⟨ep, eu, ev⟩ := phi_spec_of_ne r _ (shearDen_ne hr (phi (inverseParam x.p r) x))
    apply Frame.ext (ep.trans hp)
    · rw [eu, hp, hu, inverse_shear _ _ (shearDen_ne hr x)]
    · rw [ev, hp, hv, inverse_shear _ _ (shearDen_ne hr x)]

end Hopf.Ambient.Article
