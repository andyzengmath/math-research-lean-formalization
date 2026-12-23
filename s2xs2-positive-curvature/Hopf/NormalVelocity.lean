import Hopf.NormalStationary

/-!
# First variation of the lowered Christoffel covector on an affine normal graph
-/

noncomputable section
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

def christ (M : Tensor) (x i j : Param) (v : Motion) : Dual :=
  lowered (side v i) (side v j) (fderiv ℝ M (point x v))

/-- The first-kind Christoffel formula as a linear operator on trilinear forms. -/
private def lowerAll : First →L[ℝ] First :=
  let outer := (ContinuousLinearMap.flipₗᵢ ℝ Space Space Dual).toContinuousLinearEquiv
  let inner := (ContinuousLinearMap.flipₗᵢ ℝ Space Space ℝ).toContinuousLinearEquiv
  let post := (ContinuousLinearMap.compL ℝ Space Metric Metric) inner.toContinuousLinearMap
  let rotate := post.comp outer.toContinuousLinearMap
  (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ First + outer.toContinuousLinearMap - rotate)

private theorem lowerAll_apply (C : First) (a b : Space) :
    lowerAll C a b = lowered a b C := rfl

private def pointRate : Motion →L[ℝ] Space :=
  ver.comp (ContinuousLinearMap.fst ℝ Param (Param × Param))

private def sideRate (k : Param) : Motion →L[ℝ] Space :=
  let slots := ContinuousLinearMap.snd ℝ Param (Param × Param)
  ver.comp (k.1 • ((ContinuousLinearMap.fst ℝ Param Param).comp slots) +
    k.2 • ((ContinuousLinearMap.snd ℝ Param Param).comp slots))

private theorem sideRate_apply (i : Param) (v : Motion) :
    sideRate i v = ver (incline v i) := rfl

variable {M P : Tensor} {x : Param}

theorem Regular.smooth_christ (h : Regular M x) (i j : Param) :
    ContDiffAt ℝ ∞ (christ M x i j) 0 := by
  have hp : ContDiff ℝ ∞ (point x) := contDiff_const.add pointRate.contDiff
  have hs (k : Param) : ContDiff ℝ ∞ (fun w : Motion ↦ side w k) :=
    contDiff_const.add (sideRate k).contDiff
  have hm := h.smooth.self_of_nhds.fderiv_right (m := ∞) (by simp)
  rw [← point_zero] at hm
  have hc := lowerAll.contDiff.contDiffAt.comp 0 (hm.comp 0 hp.contDiffAt)
  exact (hc.clm_apply (hs i).contDiffAt).clm_apply (hs j).contDiffAt

theorem Adapted.christ_zero (h : Adapted M x) (i j : Param) : christ M x i j 0 = 0 := by
  simpa only [christ, side_zero, point_zero] using h.parallel.self_of_nhds i j

private theorem christ_rate (h : Regular M x) (v : Motion) (i j : Param) :
    d v (christ M x i j) 0 =
      lowered (hor i) (hor j) (fderiv ℝ (fderiv ℝ M) (hor x) (ver v.1)) +
      lowered (ver (incline v i)) (hor j) (fderiv ℝ M (hor x)) +
      lowered (hor i) (ver (incline v j)) (fderiv ℝ M (hor x)) := by
  have hp : HasFDerivAt (point x) pointRate 0 := pointRate.hasFDerivAt.const_add (hor x)
  have hs (k : Param) : HasFDerivAt (fun w : Motion ↦ side w k) (sideRate k) 0 :=
    (sideRate k).hasFDerivAt.const_add (hor k)
  have hm := h.smooth.self_of_nhds.fderiv_right (m := ∞) (by simp)
  rw [← point_zero] at hm
  have hc := lowerAll.hasFDerivAt.comp 0
    ((hm.differentiableAt (by simp)).hasFDerivAt.comp 0 hp)
  have he := (hc.clm_apply (hs i)).clm_apply (hs j)
  refine (DFunLike.congr_fun he.fderiv v).trans ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Function.comp_apply, point_zero, side_zero, lowerAll_apply, sideRate_apply]
  abel

theorem Adapted.christ_horizontal (h : Adapted M x) (v : Motion) (i j k : Param) :
    d v (christ M x i j) 0 (hor k) = 0 := by
  rw [christ_rate h.toRegular]
  simp only [add_apply, lowered_apply, h.second_normal, h.normal, h.mixed,
    h.symm_first _ (ver _) (hor _), zero_add, sub_zero, zero_div]

theorem Adapted.christ_vertical (h : Adapted M x) (v : Motion) (i j : Param) :
    (d v (christ M x i j) 0).comp ver = jacobi (coeff M) (affine x v) x i j := by
  apply ContinuousLinearMap.ext
  intro n
  simp only [ContinuousLinearMap.comp_apply, christ_rate h.toRegular, add_apply, jacobi,
    d_affine, affine_center, U_apply, A_apply]
  simp [d, lowered_apply, h.symm_first (ver n) (ver _) (hor _)]
  ring

theorem TangentZero.christ_horizontal (h : TangentZero P x) (i j k : Param) :
    christ P x i j 0 (hor k) = 0 := by
  simp [christ, lowered_apply, h.horizontal]

end Hopf.Ambient.Normal
