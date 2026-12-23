import Hopf.NormalEntries
import Hopf.Forms

/-!
# Regularity and metric compatibility of the normal operators
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

variable {M : Tensor} {x : Param} {f : Param → Param}

private theorem smooth_block {K : Param → Metric} (hK : ContDiffAt ℝ ∞ K x) :
    ContDiffAt ℝ ∞ (fun z ↦ block (K z)) x := by
  apply smooth_operator
  apply smooth_operator
  exact (hK.fst'.fst'.clm_apply (ver.contDiff.contDiffAt.comp _ contDiffAt_fst.snd)).clm_apply
    (ver.contDiff.contDiffAt.comp _ contDiffAt_snd)

private theorem Regular.smooth_first (h : Regular M x) :
    ContDiffAt ℝ ∞ (fun z ↦ fderiv ℝ M (hor z)) x :=
  (h.smooth.self_of_nhds.fderiv_right (m := ∞) (by simp)).comp x hor.contDiff.contDiffAt

theorem Regular.smooth_B (h : Regular M x) :
    ContDiffAt ℝ ∞ (fun z ↦ (coeff M z).B) x :=
  smooth_block (h.smooth.self_of_nhds.comp x hor.contDiff.contDiffAt)

private theorem Regular.smooth_U (h : Regular M x) (i : Param) :
    ContDiffAt ℝ ∞ (fun z ↦ (coeff M z).U i) x := by
  apply smooth_operator
  apply smooth_operator
  simp only [U_apply, lowered_apply]
  have hc := h.smooth_first.fst' (y := (0 : Param)) |>.fst' (y := (0 : Param))
  let p : (Param × Param) × Param := ((x, 0), 0)
  have ha : ContDiffAt ℝ ∞ (fun q ↦ ver q.1.2) p :=
    ver.contDiff.contDiffAt.comp p contDiffAt_fst.snd
  have hb : ContDiffAt ℝ ∞ (fun q ↦ ver q.2) p := ver.contDiff.contDiffAt.comp p contDiffAt_snd
  have hi := contDiffAt_const (𝕜 := ℝ) (n := ∞) (c := hor i) (x := p)
  exact ((((hc.clm_apply hi).clm_apply ha |>.clm_apply hb).add
    (((hc.clm_apply ha).clm_apply hi).clm_apply hb)).sub
    (((hc.clm_apply hb).clm_apply hi).clm_apply ha)).div_const 2

private theorem Regular.smooth_A (h : Regular M x) (i j : Param) :
    ContDiffAt ℝ ∞ (fun z ↦ (coeff M z).A i j) x := by
  apply smooth_block
  apply contDiffAt_const.clm_comp
  have h₁ := h.smooth.self_of_nhds.fderiv_right (m := ∞) (by simp)
  exact (h₁.fderiv_right (m := ∞) (by simp)).comp x hor.contDiff.contDiffAt

theorem Regular.smooth_D (h : Regular M x) : ContDiffAt ℝ ∞ (D M) x := by
  have hs (i j : Param) : ContDiffAt ℝ ∞ (fun z ↦ shape M z i j) x :=
    ((lowered (hor i) (hor j)).contDiff.contDiffAt.comp x h.smooth_first).clm_comp contDiffAt_const
  exact (hs eU eU).prodMk ((hs eU eV).prodMk (hs eV eV))

theorem Regular.smooth_J (h : Regular M x) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (J (coeff M) f) x := by
  have hj (i j : Param) : ContDiffAt ℝ ∞ (fun z ↦ jacobi (coeff M) f z i j) x :=
    (((h.smooth_B.clm_apply (smooth_d (smooth_d hf j) i)).add
      ((h.smooth_U i).clm_apply (smooth_d hf j))).add
      ((h.smooth_U j).clm_apply (smooth_d hf i))).add ((h.smooth_A i j).clm_apply hf)
  exact (hj eU eU).prodMk ((hj eU eV).prodMk (hj eV eV))

theorem Regular.smooth_T (h : Regular M x) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (T (coeff M) f) x := by
  have hn (i : Param) :
      ContDiffAt ℝ ∞ (fun z ↦ normalD (coeff M z) i (f z) (d i f z)) x :=
    (h.smooth_B.clm_apply (smooth_d hf i)).add ((h.smooth_U i).clm_apply hf)
  exact ((hn eU).const_smul (2 : ℝ)).prodMk ((hn eV).prodMk contDiffAt_const)

theorem Regular.symm_first (h : Regular M x) (u v w : Space) :
    fderiv ℝ M (hor x) u v w = fderiv ℝ M (hor x) u w v := by
  have hd := (h.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have ev (a b : Space) :
      d u (fun z ↦ M z a b) (hor x) = fderiv ℝ M (hor x) u a b := by
    have r := (hd.clm_apply (hasFDerivAt_const a (hor x))).clm_apply
      (hasFDerivAt_const b (hor x))
    exact (DFunLike.congr_fun r.fderiv u).trans (by simp)
  rw [← ev, ← ev]
  exact d_congr (h.symmetric.mono fun _ hs ↦ hs v w) u

theorem Regular.energy (h : Regular M x) (hf : ContDiffAt ℝ ∞ f x) :
    d eV (fun z ↦ (coeff M z).B (f z) (f z)) x = 2 * (T (coeff M) f x).2.1 (f x) := by
  have hm := (h.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp x hor.hasFDerivAt
  have hv := ver.hasFDerivAt.comp x (hf.differentiableAt (by simp)).hasFDerivAt
  have r := (hm.clm_apply hv).clm_apply hv
  apply (DFunLike.congr_fun r.fderiv eV).trans
  simp only [T, normalD, add_apply, B_apply, U_apply, lowered_apply, d, Function.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [h.symmetric.self_of_nhds (ver (f x)) _, h.symm_first (ver (f x)) (hor eV) (ver (f x))]
  ring

end Hopf.Ambient.Normal
