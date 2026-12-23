import Hopf.LatitudeChange
import Hopf.LatitudeJacobi
import Hopf.LatitudeHeights

/-!
# Frames represented by an affine latitude graph
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface

open Cheeger
open Normal (Motion point affine)

def graphCols (x : Param) (v : Motion) : Columns :=
  (chart (point x v), column x v eU, column x v eV)

theorem smooth_graphCols (x : Param) : ContDiff ℝ ∞ (graphCols x) := by
  have hp : ContDiff ℝ ∞ (point x) := by unfold point; fun_prop
  have hc := contDiff_iff_contDiffAt.mpr smooth_chart
  have col (i : Param) : ContDiff ℝ ∞ (fun v ↦ column x v i) := by
    have hs : ContDiff ℝ ∞ (fun v ↦ Normal.side v i) := by
      simp only [Normal.side, Normal.incline, Normal.combine_apply]
      fun_prop
    exact ((hc.fderiv_right (m := ∞) (by simp)).comp hp).clm_apply hs
  exact (hc.comp hp).prodMk ((col eU).prodMk (col eV))

theorem independent {x : Param} {v : Motion} (hn : Nonpolar (point x v)) :
    Independent (column x v eU) (column x v eV) := by
  intro a b he
  change a • column x v eU + b • column x v eV = 0 at he
  simp only [column, d, ← map_smul, ← map_add] at he
  have eq := injective hn (he.trans (map_zero _).symm)
  simpa [Normal.side, Normal.hor, Normal.ver, eU, eV] using congrArg Prod.fst eq

def frame (x : Param) (v : Motion) (hn : Nonpolar (point x v)) : Frame ℝ :=
  ⟨chart (point x v), column x v eU, column x v eV, unit _, tangent _ _, tangent _ _,
    independent hn⟩

theorem graphCols_zero (x : Param) : graphCols x 0 = columns (angularFrame x) := by
  simp only [graphCols, column, Normal.point_zero, Normal.side_zero, chart_hor, d_hor,
    d_eU_belt, d_eV_belt]
  rfl

private theorem graph_scale (x : Param) (v : Motion) (s : ℝ) :
    Normal.graph x (s • v) = Normal.immersion (affine x v) s := by
  funext y
  simp only [Normal.graph, affine, Normal.incline, Normal.combine_apply, Normal.immersion,
    Prod.smul_fst, Prod.smul_snd, smul_add, smul_comm s]

theorem graphCols_ray (x : Param) (v : Motion) (s : ℝ) :
    graphCols x (s • v) = baseCols x (affine x v) s := by
  have h : displaced (affine x v) (s, 0) = chart ∘ Normal.graph x (s • v) := by
    rw [graph_scale, chart_immersion]
  simp only [graphCols, column, baseCols, h, column_comp (Normal.smooth_graph _ _),
    Normal.d_graph, Function.comp_apply, Normal.graph_center]

theorem derivative_graphCols (x : Param) (v : Motion) :
    d v (graphCols x) 0 = Deformation.liftHeights (heightsMap v) := by
  have h : HasDerivAt (fun s : ℝ ↦ s • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hd := ((smooth_graphCols x).differentiable (by simp) 0).hasFDerivAt
  have eq := (hd.comp_hasDerivAt_of_eq 0 h (by simp)).deriv
  rw [d, ← eq, Function.comp_def, funext (graphCols_ray x v),
    deriv_baseCols x (Normal.smooth_affine x v), ← heights_jet, Normal.jet_affine]

end Hopf.Ambient.Latitude
