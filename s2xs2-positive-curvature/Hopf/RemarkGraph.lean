import Hopf.RemarkCircle
import Hopf.RemarkMirror
import Hopf.SurfaceEntry

/-!
# Graph surfaces for moving equatorial frames
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Surface

/-- Add the prescribed change of the two tangent columns to the centered torus chart. -/
def graphSurface (z : Anchor) (q : ℝ → Columns) (s : ℝ) (y : Param) : E :=
  torusChart z y + y.1 • ((q s).2.1 - (q 0).2.1) + y.2 • ((q s).2.2 - (q 0).2.2)

theorem graphSurface_at_zero (z : Anchor) (q : ℝ → Columns) :
    graphSurface z q 0 = torusChart z := by
  funext y
  simp [graphSurface]

theorem graphSurface_zero {z : Anchor} (hz : z ∈ anchors) (q : ℝ → Columns) (s : ℝ) :
    graphSurface z q s 0 = 0 := by
  simp [graphSurface, torusChart_zero hz]

theorem graphSurface_smooth {z : Anchor} (hz : z ∈ anchors) (q : ℝ → Columns) (s : ℝ) :
    ContDiffAt ℝ ∞ (graphSurface z q s) 0 := by
  unfold graphSurface
  exact ((torusChart_smooth hz).add (contDiffAt_fst.smul contDiffAt_const)).add
    (contDiffAt_snd.smul contDiffAt_const)

theorem graphSurface_smooth_joint {z : Anchor} (hz : z ∈ anchors) {q : ℝ → Columns}
    (hq : ContDiffAt ℝ ∞ q 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (graphSurface z q)) (0, 0) := by
  have hc := (torusChart_smooth hz).comp ((0, 0) : ℝ × Param) contDiffAt_snd
  have hq' := hq.comp ((0, 0) : ℝ × Param) contDiffAt_fst
  exact (hc.add (contDiffAt_snd.fst.smul (hq'.snd.fst.sub contDiffAt_const))).add
    (contDiffAt_snd.snd.smul (hq'.snd.snd.sub contDiffAt_const))

private theorem d_graphSurface {z : Anchor} (hz : z ∈ anchors) (q : ℝ → Columns) (s : ℝ)
    (i : Param) :
    d i (graphSurface z q s) 0 = angularVector z i +
      i.1 • ((q s).2.1 - (q 0).2.1) + i.2 • ((q s).2.2 - (q 0).2.2) := by
  have hc := ((torusChart_smooth hz).differentiableAt (by simp)).hasFDerivAt
  have hu := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Param))).smul_const
    ((q s).2.1 - (q 0).2.1)
  have hv := (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : Param))).smul_const
    ((q s).2.2 - (q 0).2.2)
  rw [← d_torusChart hz]
  exact DFunLike.congr_fun ((hc.fun_add hu).fun_add hv).fderiv i

theorem graphSurface_dU {z : Anchor} (hz : z ∈ anchors) {q : ℝ → Columns}
    (h0 : q 0 = columns (Deformation.angularFrame z hz)) (s : ℝ) :
    d eU (graphSurface z q s) 0 = (q s).2.1 := by
  have hu : angularVector z eU = (q 0).2.1 := by
    rw [h0]
    change torusVector _ _ 1 0 = torusU _ _
    simp [torusVector, torusU, scale3, zero3]
  rw [d_graphSurface hz, hu]
  simp [eU]

theorem graphSurface_dV {z : Anchor} (hz : z ∈ anchors) {q : ℝ → Columns}
    (h0 : q 0 = columns (Deformation.angularFrame z hz)) (s : ℝ) :
    d eV (graphSurface z q s) 0 = (q s).2.2 := by
  have hv : angularVector z eV = (q 0).2.2 := by
    rw [h0]
    change torusVector _ _ 0 1 = torusV _ _
    simp [torusVector, torusV, scale3, zero3]
  rw [d_graphSurface hz, hv]
  simp [eV]

private theorem graphSurface_reflect {z : Anchor} (hz : z ∈ anchors) (hm : z.2 = eC)
    {q : ℝ → Columns} (hq : ∀ s, q (-s) = reflectColumns (q s)) (s : ℝ) :
    graphSurface z q (-s) = mirror ∘ graphSurface z q s := by
  have h0 : reflectColumns (q 0) = q 0 := by simpa only [neg_zero] using (hq 0).symm
  have hu : mirror (q 0).2.1 = (q 0).2.1 := congrArg (fun w : Columns ↦ w.2.1) h0
  have hv : mirror (q 0).2.2 = (q 0).2.2 := congrArg (fun w : Columns ↦ w.2.2) h0
  funext y
  simp only [Function.comp_apply, graphSurface, hq s, map_add, map_smul, map_sub,
    mirror_torusChart hz hm, hu, hv]
  rfl

private theorem d_mirror (P : Param → E) (i y : Param) :
    d i (mirror ∘ P) y = mirror (d i P y) := by
  have inv : mirror.comp mirror = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext mirror_involutive
  let M := ContinuousLinearEquiv.ofContinuousLinearMap mirror mirror inv inv
  exact DFunLike.congr_fun (M.comp_fderiv (f := P) (x := y)) i

/-- At every surface parameter, reflection kills the rate of each induced metric entry. -/
theorem graph_rate {g : Auxiliary.Field} {t : ℝ}
    (hmir : ∀ p u v, g t (mirror p) (mirror u) (mirror v) = g t p u v)
    {z : Anchor} (hz : z ∈ anchors) (hm : z.2 = eC) {q : ℝ → Columns}
    (hq : ∀ s, q (-s) = reflectColumns (q s)) (i j y : Param) :
    deriv (fun s ↦ Surface.entry (chartOf g t (q s).1 ∘ graphSurface z q s)
      (graphSurface z q s) i j y) 0 = 0 := by
  let f (s : ℝ) := Surface.entry (chartOf g t (q s).1 ∘ graphSurface z q s)
    (graphSurface z q s) i j y
  have even : (fun s ↦ f (-s)) = f := by
    funext s
    have hp : (q (-s)).1 = mirror (q s).1 := congrArg Prod.fst (hq s)
    simp only [f, Surface.entry, Function.comp_apply, hp, graphSurface_reflect hz hm hq s,
      d_mirror, chartOf_mirror hmir]
  have h := deriv_comp_neg f 0
  rw [even, neg_zero] at h
  change deriv f 0 = 0
  linarith

end Hopf.Ambient.Reduction.Auxiliary
