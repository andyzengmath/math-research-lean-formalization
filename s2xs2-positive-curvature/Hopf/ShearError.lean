import Hopf.JetSlopeBound
import Hopf.JetDistances
import Hopf.CenterJets

/-!
# From the equatorial time derivatives to spatial estimates

The displacement to an equatorial frame is compared with velocities
in the frame space and in its background flat subspace. Applying the
first derivative at that frame gives the two weighted linear terms.
-/

noncomputable section
open Filter
open scoped Topology
namespace Hopf.Ambient.Deformation
open Cheeger

attribute [local irreducible] linearValue quadraticValue heightSq frameSpace torusSpace

/-- Two errors at the test frame, measured from the chosen equatorial center. -/
def ShearError (C t : ℝ) (z : Frame ℝ) (e q : Columns) : Prop :=
  let w := ‖q - e‖
  let s := flatResidual z q
  |linearValue t q| ≤ C * (w^2 + t^2*s + t^4*w) ∧
    |quadraticValue t q - 16*t^3| ≤ C * (t^4 + w)

private theorem slope_control {e : Frame ℝ} {q : Columns} {s A B t : ℝ}
    (ha : 0 < A) (hb : 0 < B) (ht : 0 < t) (ht' : t ≤ 1) (hs : 0 ≤ s)
    (hz : heightSq (columns e) = 0)
    (hc : CenterJets A t e) (h : TangentBounds B e q s) :
    |fderiv ℝ (linearValue t) (columns e) (q - columns e)| ≤
      A * (4*B+1) * (‖q - columns e‖^2 + t^2*s + t^4*‖q - columns e‖) := by
  obtain ⟨_,full,frame,flat,_⟩ := hc
  obtain ⟨⟨u,hu,du⟩,⟨v,hv,dv⟩⟩ := h
  have hfv := (torus_codimension_four (equatorial_torus hz)).1 hv
  exact jet_slope_bound _ ha hb ht ht' hs _ u v du dv (full _)
    (frame _ ((frameSpace e).sub_mem hu hfv)) (flat v hv)

private theorem combine {x y A B C r : ℝ} (hc : A + B ≤ C) (hr : 0 ≤ r)
    (hx : |x-y| ≤ A*r) (hy : |y| ≤ B*r) : |x| ≤ C*r := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hr)
  rw [add_mul]
  have e := norm_le_norm_sub_add x y
  simp only [Real.norm_eq_abs] at e
  exact e.trans (add_le_add hx hy)

/-- The neighborhood is uniform for both endpoints and for positive time. -/
theorem shear_error_near {z : Frame ℝ} (hn : columns z ∈ normalFrames)
    (hz : heightSq (columns z) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℝ × Columns × Columns in 𝓝 (0,columns z,columns z),
      0 < p.1 → p.2.2 ∈ normalFrames → ∀ e : Frame ℝ, columns e = p.2.1 →
        heightSq (columns e) = 0 → ShearJets e → ShearError C p.1 z p.2.1 p.2.2 := by
  obtain ⟨A,ha,center⟩ := center_jet_bounds hn
  obtain ⟨B,hb,tangent⟩ := tangent_bounds hz
  obtain ⟨_,sl,si⟩ := coefficients_smooth admissible_zero hn
  obtain ⟨L,hl,lin⟩ := spatial_slice sl
  obtain ⟨Q,hq,quad⟩ := spatial_slice si
  let P := ((0 : ℝ),columns z,columns z)
  have cp : ContinuousAt (fun p : ℝ × Columns × Columns ↦ (p.1,p.2.1)) P := by fun_prop
  have cs : ContinuousAt (fun p : ℝ × Columns × Columns ↦ p.2) P := continuousAt_snd
  have ct : ContinuousAt (fun p : ℝ × Columns × Columns ↦ p.1) P := continuousAt_fst
  have small := ct.eventually_lt continuousAt_const (show P.1 < 1 from zero_lt_one)
  let K := A * (4*B+1)
  refine ⟨max (L+K) (Q+A), lt_of_lt_of_le (add_pos hq ha) (le_max_right _ _), ?_⟩
  filter_upwards [cp.eventually center,cs.eventually tangent,lin,quad,small]
    with p c d f g ht'
  intro ht norm e eq he jets
  have cen := c ht e eq he jets
  have tan := d norm e eq he
  rw [← eq] at f g ⊢
  have hs : 0 ≤ flatResidual z p.2.2 := norm_nonneg _
  have df := slope_control ha hb ht ht'.le hs he cen tan
  obtain ⟨zero,_,_,_,err⟩ := cen
  have k := f.2
  rw [zero,sub_zero] at k
  constructor
  · refine combine (le_max_left (L+K) (Q+A)) (by positivity) ?_ df
    exact k.trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
      hl.le)
  · refine combine (le_max_right (L+K) (Q+A)) (by positivity) (y :=
      quadraticValue p.1 (columns e) - 16*p.1^3) ?_ ?_
    · rw [sub_sub_sub_cancel_right]
      exact g.1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hq.le)
    · exact err.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) ha.le)

end Hopf.Ambient.Deformation
