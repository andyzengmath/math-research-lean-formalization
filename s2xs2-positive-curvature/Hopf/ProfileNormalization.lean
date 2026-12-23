import Hopf.CheegerPlanePaths

/-!
# Differential of normalization at a calibrated frame

The derivative is the projection onto the directions with vanishing probe rows
along infinitesimal changes of the ordered generators.
-/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Cheeger.Parametric

private theorem normalize_fderiv_horizontal {L : Probe} {x : Frame ℝ} (h : calibrates L x)
    {w : Columns} (hw : rows L w = 0) : fderiv ℝ (normalize L) (columns x) w = w := by
  let q : ℝ → Columns := fun s ↦ columns x + s • w
  have dq : HasDerivAt q w 0 := by
    simpa [q] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add (columns x)
  have fixed : normalize L ∘ q = q := by
    funext s
    apply normalize_fixed
    simp [q, calibrated_rows h, hw]
  have hn := normalize_smooth (ne_zero_of_eq_one (calibrated_minor h))
  have dn := (hn.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 dq
    (by simp [q])
  rw [fixed] at dn
  exact dn.unique dq

private theorem normalize_fderiv_basis {L : Probe} {x : Frame ℝ} (h : calibrates L x)
    (a : Four) : fderiv ℝ (normalize L) (columns x) (basisRate x a) = 0 := by
  obtain ⟨y, hy, h₀, hv, hline, _⟩ := basisRate_curve x a
  let D (s : ℝ) := (1 + s * a.1) * (1 + s * a.2.2.2) - (s * a.2.1) * (s * a.2.2.1)
  have hd : ContinuousAt D 0 := by
    dsimp [D]
    fun_prop
  have fixed : normalize L ∘ (fun s ↦ columns (y s)) =ᶠ[𝓝 0] fun _ ↦ columns x := by
    filter_upwards [hline, hd.eventually_ne (show D 0 ≠ 0 by simp [D])] with s hs hD
    have same : SamePlane (y s) x := by
      refine ⟨?_, 1 + s * a.1, s * a.2.1, s * a.2.2.1, 1 + s * a.2.2.2, hD, ?_, ?_⟩
      · simpa [columns, basisRate] using congrArg Prod.fst hs
      · simpa [columns, basisRate, add_smul, smul_add, smul_smul, add_assoc] using
          congrArg (fun q : Columns ↦ q.2.1) hs
      · simpa [columns, basisRate, add_smul, smul_add, smul_smul, add_assoc, add_comm,
          add_left_comm] using congrArg (fun q : Columns ↦ q.2.2) hs
    have ep := plane_eq_iff.mpr same
    have hdom : plane (y s) ∈ domain L := ep.symm ▸ center_domain h
    change normalize L (columns (y s)) = columns x
    rw [← coordinates_frame hdom, ep, coordinates_center h]
  have hn := normalize_smooth (ne_zero_of_eq_one (calibrated_minor h))
  have dq := (((columns_smooth_iff y).mpr hy).differentiableAt (by simp)).hasDerivAt
  have dn := (hn.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 dq
    (congrArg columns h₀.symm)
  rw [← hv]
  exact dn.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq fixed)

/-- At a calibrated frame, normalization subtracts the basis change read off by the probe. -/
theorem normalize_fderiv_apply {L : Probe} {x : Frame ℝ} (h : calibrates L x) (w : Columns) :
    fderiv ℝ (normalize L) (columns x) w = w - basisRate x (rows L w) := by
  have hz : rows L (w - basisRate x (rows L w)) = 0 := by
    rw [map_sub, rows_basis h, sub_self]
  simpa only [map_sub, normalize_fderiv_basis h, sub_zero] using normalize_fderiv_horizontal h hz

/-- Every ambient velocity killed by normalization is a change of the ordered generators. -/
theorem normalize_kernel {L : Probe} {x : Frame ℝ} (h : calibrates L x)
    {w : Columns} (he : fderiv ℝ (normalize L) (columns x) w = 0) :
    ∃ b : Four, w = basisRate x b := by
  rw [normalize_fderiv_apply h] at he
  exact ⟨rows L w, sub_eq_zero.mp he⟩

end Hopf.Ambient.Reduction
