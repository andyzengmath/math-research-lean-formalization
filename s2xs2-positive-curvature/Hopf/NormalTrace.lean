import Hopf.NormalGraph

/-!
# Angular curvature term of an affine graph
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

def inducedEntry (M : Tensor) (x : Param) (v : Motion) (i j y : Param) : ℝ :=
  M (graph x v y) (side v i) (side v j)

def angularTerm (M : Tensor) (x : Param) (v : Motion) : ℝ :=
  traceCurl (inducedEntry M x v) x

/-- Metric Hessian part of the coordinate curvature formula before the factor -1/2. -/
def secondPart (R : Second) (i j : Space) : ℝ :=
  R j j i i + R i i j j - 2 * R i j i j

variable {x : Param} {M : Tensor}

private theorem fixed_pair {A : Param → Metric} {x : Param}
    (h : DifferentiableAt ℝ A x) (u : Param) (i j : Space) :
    d u (fun y ↦ A y i j) x = d u A x i j := by
  have r := (h.hasFDerivAt.clm_apply (hasFDerivAt_const i x)).clm_apply (hasFDerivAt_const j x)
  exact (DFunLike.congr_fun r.fderiv u).trans (by simp [d])

private theorem fixed_pair_twice {A : Param → Metric} {x : Param}
    (h : ContDiffAt ℝ ∞ A x) (u v : Param) (i j : Space) :
    d u (d v (fun y ↦ A y i j)) x = d u (d v A) x i j := by
  apply (d_congr ((eventually_diff h).mono fun _ h' ↦ fixed_pair h' v i j) u).trans
  exact fixed_pair ((smooth_d h v).differentiableAt (by simp)) u i j

theorem dd_inducedEntry (v : Motion) (h : ContDiffAt ℝ ∞ M (point x v)) (a b i j : Param) :
    d a (d b (inducedEntry M x v i j)) x =
      fderiv ℝ (fderiv ℝ M) (point x v) (side v a) (side v b) (side v i) (side v j) := by
  rw [← graph_center] at h
  have hg := (smooth_graph x v).contDiffAt (x := x)
  refine (fixed_pair_twice (h.comp x hg) a b (side v i) (side v j)).trans ?_
  rw [dd_chain h hg, d_graph, d_graph, graph_center]
  simp [d]

theorem angularTerm_eq (v : Motion) (h : ContDiffAt ℝ ∞ M (point x v)) :
    angularTerm M x v =
      secondPart (fderiv ℝ (fderiv ℝ M) (point x v)) (side v eU) (side v eV) := by
  simp only [angularTerm, traceCurl, angularCurl, dd_inducedEntry v h, secondPart]

theorem Regular.smooth_angularTerm (h : Regular M x) : ContDiffAt ℝ ∞ (angularTerm M x) 0 := by
  have hp : ContDiff ℝ ∞ (point x) := by unfold point; fun_prop
  have ne := (hp.continuous.continuousAt (x := 0)).eventually
    (show ∀ᶠ q in 𝓝 (point x 0), ContDiffAt ℝ ∞ M q by simpa using h.smooth)
  have hm := h.smooth.self_of_nhds
  rw [← point_zero] at hm
  have h2 := ((hm.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).comp
    0 hp.contDiffAt
  have si (i : Param) : ContDiff ℝ ∞ (fun v ↦ side v i) := by
    simp only [side, incline, combine_apply]
    fun_prop
  apply ContDiffAt.congr_of_eventuallyEq _ (ne.mono fun v hv ↦ angularTerm_eq v hv)
  change ContDiffAt ℝ ∞ (fun v ↦ secondPart
    ((fderiv ℝ (fderiv ℝ M) ∘ point x) v) (side v eU) (side v eV)) 0
  have hu := (si eU).contDiffAt (x := 0)
  have hv := (si eV).contDiffAt (x := 0)
  exact ((((h2.clm_apply hv).clm_apply hv).clm_apply hu).clm_apply hu |>.add
    ((((h2.clm_apply hu).clm_apply hu).clm_apply hv).clm_apply hv)).sub
      (contDiffAt_const.mul ((((h2.clm_apply hu).clm_apply hv).clm_apply hu).clm_apply hv))

theorem angularTerm_zero (M : Tensor) (x : Param) : angularTerm M x 0 = curlQ M x := by
  have e (i j : Param) : inducedEntry M x 0 i j = restriction M i j := by
    funext y
    simp only [inducedEntry, graph_zero, side_zero, restriction]
  simp only [angularTerm, traceCurl, e, curlQ]

end Hopf.Ambient.Normal
