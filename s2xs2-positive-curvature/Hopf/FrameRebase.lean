import Hopf.PlaneHessian
import Hopf.EquatorShear

/-!
# Changing the generators along a curve

Passing to the angular basis at a fixed equatorial frame requires
only a constant invertible change of generators along the curve.
Both the sheared values and the property of being a background flat
plane are invariant under this operation.
-/

noncomputable section
open Filter
open scoped ContDiff Topology
namespace Hopf.Ambient.Deformation
open Cheeger

private theorem combine_rows (u v : E) (a b c d r s : ℝ) :
    r • (a • u + b • v) + s • (c • u + d • v) =
      (r*a+s*c) • u + (r*b+s*d) • v := by
  simp only [smul_add, smul_smul, add_smul]
  ac_rfl

theorem SamePlane.symm {x y : Frame ℝ} (h : SamePlane x y) : SamePlane y x := by
  obtain ⟨hp,a,b,c,d,hd,hu,hv⟩ := h
  let D := a*d - b*c
  have ne : D ≠ 0 := hd
  refine ⟨hp.symm,d/D,-b/D,-c/D,a/D,?_,?_,?_⟩
  · have e : d/D*(a/D) - -b/D*(-c/D) = 1/D := by
      dsimp [D]
      field_simp
    exact e ▸ one_div_ne_zero ne
  · rw [hu,hv,combine_rows]
    have e : d/D*a + -b/D*c = 1 := by
      apply Eq.trans _ (div_self ne)
      dsimp [D]
      ring
    have f : d/D*b + -b/D*d = 0 := by ring
    rw [e,f,one_smul,zero_smul,add_zero]
  · rw [hu,hv,combine_rows]
    have e : -c/D*a + a/D*c = 0 := by ring
    have f : -c/D*b + a/D*d = 1 := by
      apply Eq.trans _ (div_self ne)
      dsimp [D]
      ring
    rw [e,f,zero_smul,one_smul,zero_add]

theorem SamePlane.sheared_eq {x y : Frame ℝ} (h : SamePlane x y) (t r : ℝ) :
    sheared t r (columns x) = sheared t r (columns y) := by
  obtain ⟨p,a,b,c,d,ne,u,v⟩ := h
  rw [columns,columns,p,u,v,sheared_basis t r y.hp _ _ _ _ _ _ ne]

theorem SamePlane.onTorus {x y : Frame ℝ} (h : SamePlane x y) (hy : OnTorus y) :
    OnTorus x := by
  rw [← background_zero_iff_torus] at hy ⊢
  have e : x.p = y.p := h.1
  obtain ⟨a,b,c,d,ne,u,v⟩ := h.2
  rw [sec,e,u,v,sectionValue_basis 0 0 y.hp _ _ _ _ _ _ ne]
  exact hy

private def withRows (a b c d : ℝ) (hd : a*d - b*c ≠ 0) (x : Frame ℝ) : Frame ℝ where
  p := x.p
  u := a • x.u + b • x.v
  v := c • x.u + d • x.v
  hp := x.hp
  hu := by
    apply tangent_of_radial_zero x.hp
    simp [radial_zero x.hu, radial_zero x.hv]
  hv := by
    apply tangent_of_radial_zero x.hp
    simp [radial_zero x.hu, radial_zero x.hv]
  independent := by
    intro r s h
    obtain ⟨e,f⟩ := x.independent _ _ ((combine_rows x.u x.v a b c d r s).symm.trans h)
    have hr : r * (a*d - b*c) = 0 := by linear_combination d * e - c * f
    have hs : s * (a*d - b*c) = 0 := by linear_combination a * f - b * e
    exact ⟨(mul_eq_zero.mp hr).resolve_right hd, (mul_eq_zero.mp hs).resolve_right hd⟩

theorem rebase_curve {x : ℝ → Frame ℝ} (hx : FrameCurve x) {z : Frame ℝ}
    (h : SamePlane z (x 0)) :
    ∃ y : ℝ → Frame ℝ, FrameCurve y ∧ y 0 = z ∧ ∀ s, SamePlane (y s) (x s) := by
  obtain ⟨p,a,b,c,d,ne,u,v⟩ := h
  have sm (r s : ℝ) : ContDiffAt ℝ ∞ (fun t ↦ r • (x t).u + s • (x t).v) 0 :=
    ((contDiffAt_const (c := r)).smul hx.2.1).add ((contDiffAt_const (c := s)).smul hx.2.2)
  exact ⟨fun s ↦ withRows a b c d ne (x s), ⟨hx.1,sm a b,sm c d⟩,
    Frame.ext p.symm u.symm v.symm, fun _ ↦ ⟨rfl,a,b,c,d,ne,rfl,rfl⟩⟩

private theorem slope_along {t : ℝ} (ha : Admissible t 0)
    {x : ℝ → Frame ℝ} (hx : FrameCurve x) :
    deriv (fun s ↦ linearValue t (columns (x s))) 0 = shearSlope (x 0) (frameSpeed x) t := by
  have df := ((linear_smooth_at ha (x 0)).differentiableAt (by simp)).hasFDerivAt
  have dg := (((columns_smooth_iff x).mpr hx).differentiableAt (by simp)).hasDerivAt
  exact (df.comp_hasDerivAt 0 dg).deriv

theorem slope_rebase {x y : ℝ → Frame ℝ} (hx : FrameCurve x) (hy : FrameCurve y)
    (h : ∀ s, SamePlane (y s) (x s)) :
    shearSlope (x 0) (frameSpeed x) =ᶠ[𝓝 0] shearSlope (y 0) (frameSpeed y) := by
  obtain ⟨d,hd,A⟩ := admissible_box
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with t ht
  have ha := A t 0 (by simpa [Metric.mem_ball] using ht) (by rwa [abs_zero])
  have e (s : ℝ) : linearValue t (columns (y s)) = linearValue t (columns (x s)) := by
    unfold linearValue
    rw [funext ((h s).sheared_eq t)]
  rw [← slope_along ha hx, ← slope_along ha hy]
  simp only [e]

end Hopf.Ambient.Deformation
