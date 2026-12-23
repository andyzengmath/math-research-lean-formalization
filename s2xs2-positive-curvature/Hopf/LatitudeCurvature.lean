import Hopf.LatitudeAdapted
import Hopf.LatitudeChange
import Hopf.LatitudeCovariant
import Hopf.NormalGeometric

/-!
# Twice sectional curvature on affine latitude graphs
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface
open Normal (Space Motion point side graph)

attribute [local irreducible] gForm chartMetric sectionValue metric

private theorem graph_entry (t r : ℝ) (x : Param) (v : Motion) :
    induced t r (chart ∘ graph x v) = Normal.inducedEntry (metric t r) x v := by
  funext i j y
  simp only [induced, Normal.inducedEntry, metric, pull_apply, gForm_apply,
    column_comp (Normal.smooth_graph x v), Normal.d_graph, Function.comp_apply]

private theorem graph_lower {t r : ℝ} (ht : Admissible t r) (x : Param) (v : Motion)
    (i j : Param) (n : Space) :
    gForm t r (chart (point x v)) (covariant t r (chart ∘ graph x v) x i j)
      (d n chart (point x v)) =
      Normal.lowered (side v i) (side v j) (fderiv ℝ (metric t r) (point x v)) n := by
  have hz : d i (fun _ : Param ↦ side v j) x = 0 := by simp [d]
  simpa only [Normal.d_graph, Normal.graph_center, hz, map_zero, zero_apply, zero_add] using
    covariant_lower ht (Normal.smooth_graph x v) x i j n

theorem graph_covariant {t r : ℝ} (ht : Admissible t r) (x : Param) (v : Motion)
    (hn : Nonpolar (point x v)) (i j : Param) :
    covariant t r (chart ∘ graph x v) x i j =
      d (Normal.gamma4 (metric t r) (point x v) (side v i) (side v j)) chart (point x v) := by
  have htang := covariant_tangent (P := chart ∘ graph x v) ht (fun y ↦ unit _) x i j
  simp only [Function.comp_apply, Normal.graph_center] at htang
  obtain ⟨u, hu⟩ := onto hn htang
  rw [← hu]
  apply congrArg (fun w : Space ↦ d w chart (point x v))
  apply (invertible ht hn).injective
  apply ContinuousLinearMap.ext
  intro n
  rw [Normal.gamma4_lower (invertible ht hn)]
  calc
    metric t r (point x v) u n =
        gForm t r (chart (point x v)) (covariant t r (chart ∘ graph x v) x i j)
          (d n chart (point x v)) := by rw [metric, pull_apply, hu]
    _ = _ := graph_lower ht x v i j n

/-- Twice sectional curvature of the plane with the two affine graph generators. -/
theorem F_eq {t r : ℝ} (ht : Admissible t r) (x : Param) (v : Motion)
    (hn : Nonpolar (point x v)) :
    Normal.F (metric t r) x v =
      2 * sectionValue t r (chart (point x v)) (column x v eU) (column x v eV) := by
  have hg := Normal.smooth_graph x v
  have hd (i : Param) : d i (chart ∘ graph x v) x = column x v i := by
    rw [column_comp hg, Normal.d_graph, Normal.graph_center, column]
  have sec := surface_section ht (smooth_comp hg) (fun y ↦ unit _) x
  simp only [hd, Function.comp_apply, Normal.graph_center] at sec
  have area : surfaceArea t r (chart ∘ graph x v) x =
      Normal.gram (metric t r (point x v)) (side v eU) (side v eV) := by
    simp only [surfaceArea, areaSq, hd, Normal.gram, metric, pull_apply, column,
      Function.comp_apply, Normal.graph_center]
  have pair (i j k l : Param) :
      gForm t r (chart (point x v)) (covariant t r (chart ∘ graph x v) x i j)
        (covariant t r (chart ∘ graph x v) x k l) =
        Normal.lowered (side v i) (side v j) (fderiv ℝ (metric t r) (point x v))
          (Normal.gamma4 (metric t r) (point x v) (side v k) (side v l)) := by
    rw [graph_covariant ht x v hn k l]
    exact graph_lower ht x v i j _
  rw [Normal.F, sec, area, ← mul_div_assoc]
  dsimp only
  congr 2
  rw [Normal.riemann_numerator (Eventually.of_forall (smooth_metric t r))
    (Eventually.of_forall (symmetric_metric t r)) (invertible ht hn)]
  rw [surfaceNum, graph_entry]
  change _ = -Normal.angularTerm (metric t r) x v / 2 + _
  rw [Normal.angularTerm_eq v (smooth_metric t r _)]
  simp only [bend, Function.comp_apply, Normal.graph_center, pair, Normal.gamma4]
  ring

end Hopf.Ambient.Latitude
