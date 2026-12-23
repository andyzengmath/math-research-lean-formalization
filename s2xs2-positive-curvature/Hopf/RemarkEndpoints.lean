import Hopf.AnchorLimits
import Hopf.RemarkBundle
import Hopf.RemarkCoefficients

/-!
# Extension of the auxiliary Schur formulas to collinear axes
-/

noncomputable section

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation

private theorem noncollinear_dense : Dense {z : Axes | |dot z.val.1.1 z.val.1.2| < 1} := by
  intro z
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  by_contra h
  have bound := extend_anchors (f := fun q ↦ dist z.val q - ε) z.val z.property
    (by fun_prop) (fun q hq hi ↦ sub_nonneg.mpr (le_of_not_gt fun hd ↦ h ⟨⟨q,hq⟩,hi,hd⟩))
  simp [not_le.mpr hε] at bound

private theorem paired_continuous (j : ℝ → ℝ) (hj : ∀ C, |C| ≤ 1 → ContinuousAt j C) :
    Continuous (fun z : Axes ↦ paired j z.val) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let C (q : Axes) := dot q.val.1.1 q.val.1.2
  have hC : ContinuousAt C z := by
    unfold C dot
    fun_prop
  have hc : |C z| ≤ 1 := cosine_le z.property
  have proj (v : Vec) : ContinuousAt (fun q : Axes ↦ (dot v q.val.2)^2) z := by
    unfold dot
    fun_prop
  have hp := (hj _ hc).comp (f := C) hC
  have hm := (hj (-C z) (by rwa [abs_neg])).comp (f := fun q ↦ -C q) hC.neg
  exact ((proj eA).mul hp).add ((proj eB).mul hm)

/-- The noncollinear calculation determines the Schur coefficient on every oriented axis. -/
theorem extend_schur {b : ℝ} {K : Auxiliary.Path} (hb : Window directions b) (h : Start K b)
    (h₁ : ∀ z : Axes, deriv (K (anchorPlane z)) 0 = 0)
    (j : ℝ → ℝ) (hj : ∀ C, |C| ≤ 1 → ContinuousAt j C)
    (hi : ∀ z : Axes, |dot z.val.1.1 z.val.1.2| < 1 → schur (normal hb K) z = paired j z.val) :
    schur (normal hb K) = fun z ↦ paired j z.val := by
  apply Continuous.ext_on noncollinear_dense _ (paired_continuous j hj) (fun z hz ↦ hi z hz)
  obtain ⟨r,d,s,_,hm⟩ := h.minimum hb
  have hfirst : ∀ z, firstTime (normal hb K) z 0 = 0 := by
    intro z
    simpa only [firstTime,normal,project_zero] using h₁ z
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨e,hz,he⟩ := axis_chart z
  apply (e.symm.continuousAt_iff_continuousAt_comp_right hz).mpr
  have hl := minimum_leading hm hfirst (c := axisFrame e) ⟨e,he,rfl⟩ (e.map_source hz)
  exact hl.smooth.continuousAt

theorem wulle_continuous : ∀ C, |C| ≤ 1 → ContinuousAt wulleWeight C := by
  intro C hC
  have h := (abs_le.mp hC).1
  unfold wulleWeight
  fun_prop (disch := norm_num; linarith)

theorem direct_continuous : ∀ C, |C| ≤ 1 → ContinuousAt directWeight C := by
  intro C hC
  have h := (abs_le.mp hC).1
  unfold directWeight
  fun_prop (disch := norm_num; linarith)

end Hopf.Ambient.Reduction.Auxiliary
