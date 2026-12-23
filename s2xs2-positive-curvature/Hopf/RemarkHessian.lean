import Hopf.ProfileNormal

/-!
# The six normal Hessian directions for a fixed scalar on planes
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Tube Cheeger.Parametric

/-- At every equatorial plane the Hessian is positive in the six normal coordinates,
with a common lower bound and precisely the two angular directions in its kernel. -/
def SixPositive (K : Plane → ℝ) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ P : Plane, Equatorial P →
    ∃ (u v : ℝ) (f : Parameters → Plane) (l : Probe) (R : Columns → Parameters),
      let a : Parameters := ((u,v,0,0),0)
      let G := fun q ↦ K (f q)
      f a = P ∧ Recovered f a l R ∧ ContDiffAt ℝ ∞ G a ∧ fderiv ℝ G a = 0 ∧
      ∀ w : Parameters, 2*k * sixSquares w ≤ hess G a w w ∧
        (hess G a w = 0 ↔ w.1.2.2 = 0 ∧ w.2 = 0)

private theorem recovered_scalar_smooth {K : Plane → ℝ}
    (hsm : ∀ y : Frame ℝ, ∃ G : Columns → ℝ, ContDiffAt ℝ ∞ G (columns y) ∧
      ∀ z : Frame ℝ, G (columns z) = K (plane z))
    {f : Parameters → Plane} {a : Parameters} {l : Probe} {R : Columns → Parameters}
    (h : Recovered f a l R) : ContDiffAt ℝ ∞ (fun p ↦ K (f p)) a := by
  obtain ⟨x,_,_,hx⟩ := coordinates_spec h.1
  obtain ⟨G,hG,hval⟩ := hsm x
  rw [hx] at hG
  apply (hG.comp a h.2.1.self_of_nhds).congr_of_eventuallyEq
  filter_upwards [h.domain_near] with p hp
  obtain ⟨y,hy,_,he⟩ := coordinates_spec hp
  change K (f p) = G (coordinates l (f p))
  simpa only [hy,he] using (hval y).symm

attribute [local irreducible] project

/-- A quadratic tube estimate at a fixed nonzero time controls the full transverse Hessian. -/
theorem six_positive {b r t c : ℝ} (hb : Window directions b) (s : Motion) (K : Plane → ℝ)
    (hr : 0 < r) (hc : 0 < c) (ht : t ≠ 0)
    (hsm : ∀ y : Frame ℝ, ∃ G : Columns → ℝ, ContDiffAt ℝ ∞ G (columns y) ∧
      ∀ z : Frame ℝ, G (columns z) = K (plane z))
    (hs : ∀ e : OpenPartialHomeomorph Axes Four, AxisChart e → ∀ x ∈ e.target,
      Tube.SmoothNear (fun y ↦ s (e.symm y) t) x)
    (hz : ∀ z : Axes, tiltSq z.val = 0 → s z t = 0)
    (hg : ∀ P, 0 ≤ K P ∧ (K P = 0 ↔ Equatorial P))
    (hl : ∀ (z : Axes) (v : Four), ‖v‖ < r →
      c * (‖v - s z t‖^2 + t^2 * tiltSq z.val) ≤ K (project hb (z,v))) : SixPositive K := by
  let k := c * min (1/4) (t^2)
  have hk : 0 < k := by unfold k; positivity
  have hpow : (Real.sqrt |t|)^4 = t^2 := by
    rw [show (4 : ℕ) = 2*2 from rfl, pow_mul, Real.sq_sqrt (abs_nonneg t), sq_abs]
  refine ⟨k,hk,fun P hp ↦ ?_⟩
  obtain ⟨z,e,u,v,hP,he,hsource,hex,hangle⟩ := angular_chart hp
  let x : Four := (u,v,0,0)
  let a : Parameters := (x,0)
  let shift (y : Four) := s (e.symm y) t
  let f := centeredMap hb e s t
  let G (q : Parameters) := K (f q)
  have hx : x ∈ e.target := by simpa only [x,hex] using e.map_source hsource
  have hi : e.symm x = z := by change e.symm (u,v,0,0) = z; rw [← hex,e.left_inv hsource]
  have htilt : tiltSq (e.symm x).val = 0 := by simpa [x] using hangle.self_of_nhds.2.1
  have h₀ : shift x = 0 := hz _ htilt
  have hshift : SmoothNear shift x := hs e he x hx
  obtain ⟨l,R,hR⟩ := recover_center directions_normal hb he hx
  have hrec : Recovered f a l (recenter (-shift) ∘ R) := recovered_recenter hR h₀ hshift
  have hcenter : f a = P := by
    change project hb (e.symm x,0 + shift x) = P
    rw [h₀,zero_add,project_zero,hi,hP]
  have hG : ContDiffAt ℝ ∞ G a := recovered_scalar_smooth hsm hrec
  have hn (q : Parameters) : 0 ≤ G q := (hg _).1
  have hzero : G a = 0 := (hg _).2.mpr (hcenter.symm ▸ hp)
  have hm : IsLocalMin G a := Eventually.of_forall fun q ↦ hzero.trans_le (hn q)
  refine ⟨u,v,f,l,_,hcenter,hrec,hG,hm.fderiv_eq_zero,six_hessian hk hG hn ?_⟩
  have hv : ‖(recenter shift a).2‖ < r := by simpa [recenter,a,h₀] using hr
  have hcont := (recenter_smooth hshift 0).self_of_nhds.continuousAt
  filter_upwards [hcont.snd.norm.eventually_lt continuousAt_const hv,
    continuousAt_fst.eventually hangle] with q hq ha
  have hnear := hl (e.symm q.1) (q.2 + s (e.symm q.1) t) hq
  rw [add_sub_cancel_right,ha.2.1] at hnear
  have hsix := sixSquares_le q (Real.sqrt |t|)
  rw [hpow] at hsix
  have hbound : k * sixSquares q ≤ G q := by
    unfold k
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsix hc.le).trans hnear
  refine ⟨hbound,?_,?_⟩
  · intro hq₀
    have hn' : 0 ≤ sixSquares q := by unfold sixSquares; positivity
    exact (sixSquares_zero q).mp
      (le_antisymm (nonpos_of_mul_nonpos_right (hbound.trans_eq hq₀) hk) hn')
  · rintro ⟨hη,hw⟩
    have hη₀ : tiltSq (e.symm q.1).val = 0 := by rw [ha.2.1,hη]; simp
    change K (project hb (e.symm q.1,q.2 + s (e.symm q.1) t)) = 0
    rw [hw,hz _ hη₀,add_zero,project_zero]
    apply (hg _).2.mpr
    apply (equatorial_iff (center _ _)).mpr
    rw [center_columns]
    exact anchor_height (e.symm q.1).property hη₀

end Hopf.Ambient.Reduction.Auxiliary
