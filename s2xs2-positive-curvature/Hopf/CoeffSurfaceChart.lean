import Hopf.RemarkCircle

/-!
# Pulling an auxiliary metric back through a centered surface chart
-/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Surface

/-- The chart pullback and ambient metric give the same induced entries on a germ. -/
theorem centered_field_entry (g : Field) {P : Param → E} {x : Param}
    (hs : ContDiff ℝ ∞ P) (hu : ∀ y, unitSphereProduct (P y)) (i j : Param) :
    ∀ᶠ y in 𝓝 x, ∀ t : ℝ,
      chartOf g t (P x) (Surface.centered P x y)
        (d i (Surface.centered P x) y) (d j (Surface.centered P x) y) =
        g t (P y) (d i P y) (d j P y) := by
  let p := P x
  let Q := Surface.centered P x
  have ht (y : Param) : tangentAt p (Q y) := chartInv_tangent _ _ (hu x)
  have hp : chartPatch p (P x) := ⟨by norm_num [p,(hu x).1], by norm_num [p,(hu x).2]⟩
  have he : position p ∘ Q =ᶠ[𝓝 x] P := by
    filter_upwards [hs.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_chartPatch p).mem_nhds hp)] with y hy
    change chart p (proj p (Q y)) = P y
    rw [proj_eq (ht y)]
    exact chart_chartInv p (P y) (hu x) (hu y) hy
  have hr : radial p ∘ Q = fun _ ↦ 0 := funext fun y ↦ radial_zero (ht y)
  have hsQ : ContDiffAt ℝ ∞ Q x := centered_smooth hs.contDiffAt (hu x)
  filter_upwards [he, he.fderiv (𝕜 := ℝ), eventually_diff hsQ] with y hy hdy hQ
  have hv (k : Param) : velocity p (Q y) (d k Q y) = d k P y := by
    have hc : ContDiffAt ℝ ∞ (chart p) (proj p (Q y)) :=
      smooth_chart (p := fun _ ↦ p) contDiffAt_const (z := id) contDiffAt_id
    have hpos : HasFDerivAt (position p) (velocity p (Q y)) (Q y) :=
      (hc.differentiableAt (by simp)).hasFDerivAt.comp _ (proj p).hasFDerivAt
    exact (DFunLike.congr_fun (hpos.comp y hQ.hasFDerivAt).fderiv.symm k).trans
      (DFunLike.congr_fun hdy k)
  have hd := (radial p).fderiv_comp_left hQ
  rw [hr, fderiv_const_apply] at hd
  have hi : radial p (d i Q y) = 0 := (DFunLike.congr_fun hd i).symm
  intro t
  change g t (position p (Q y)) (velocity _ _ _) (velocity _ _ _) +
    1/3 * dot6 (radial p (d i Q y)) (radial p (d j Q y)) = _
  change position p (Q y) = P y at hy
  rw [hy, hv, hv, hi]
  simp [dot6, dot]

end Hopf.Ambient.Reduction.Auxiliary
