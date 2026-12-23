import Hopf.QuarticFactor

/-!
# Smooth extension of the fourth-order factor

All differentiability statements here concern ambient variables. The
conditions on the point and axis are imposed only at the center.
-/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Deformation

attribute [local irreducible] chartMetric angularGamma timeBlock

def U (z : Anchor) : E := torusU z.1 z.2
def V (z : Anchor) : E := torusV z.1 z.2

theorem smooth_U (z : Anchor) : ContDiffAt ℝ ∞ U z :=
  (smooth_cross contDiffAt_snd contDiffAt_fst.fst).prodMk contDiffAt_const

theorem smooth_V (z : Anchor) : ContDiffAt ℝ ∞ V z :=
  contDiffAt_const.prodMk (smooth_cross contDiffAt_snd contDiffAt_fst.snd)

theorem smooth_angularTerm (z : Anchor) :
    ContDiffAt ℝ ∞ (fun w : Anchor ↦ angularTerm w.1 w.2) z := by
  have f (e : V3 ℝ) : ContDiffAt ℝ ∞ (fun w : Anchor ↦ dot e w.2) z :=
    smooth_dot contDiffAt_const contDiffAt_snd
  have g : ContDiffAt ℝ ∞ (fun w : Anchor ↦ dot w.1.1 w.1.2) z :=
    smooth_dot contDiffAt_fst.fst contDiffAt_fst.snd
  have h (x : ℝ) : ContDiffAt ℝ ∞ intrinsic x := by unfold intrinsic; fun_prop
  exact (((f eA).pow 2).mul ((h _).comp _ g)).add
    (((f eB).pow 2).mul ((h _).comp _ g.neg))

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {t : X → ℝ} {q : X → Anchor}

theorem smooth_angularGamma (ht : ContDiffAt ℝ ∞ t x) (hq : ContDiffAt ℝ ∞ q x)
    (h : Admissible (t x) 0) (hz : q x ∈ anchors) :
    ContDiffAt ℝ ∞ (fun y ↦ angularGamma (t y) (q y).1) x := by
  unfold angularGamma
  exact smooth_christoffel
    (smooth_chartMetric ht contDiffAt_const hq.fst contDiffAt_const hz.1)
    (smooth_timeBlock_d (z := fun _ ↦ 0) ht hq.fst contDiffAt_const hz.1)
    (chartMetric_positive h hz.1).invertible

theorem smooth_torusArea (ht : ContDiffAt ℝ ∞ t x) (hq : ContDiffAt ℝ ∞ q x)
    (hz : q x ∈ anchors) : ContDiffAt ℝ ∞ (fun y ↦ torusArea (t y) (q y)) x := by
  have h : ContDiffAt ℝ ∞ (fun y ↦ chartMetric (t y) 0 (q y).1 0) x :=
    smooth_chartMetric ht contDiffAt_const hq.fst contDiffAt_const hz.1
  have hu := (smooth_U _).comp x hq
  have hv := (smooth_V _).comp x hq
  exact (((h.clm_apply hu).clm_apply hu).mul ((h.clm_apply hv).clm_apply hv)).sub
    (((h.clm_apply hu).clm_apply hv).pow 2)

theorem smooth_numeratorFactor (ht : ContDiffAt ℝ ∞ t x) (hq : ContDiffAt ℝ ∞ q x)
    (h : Admissible (t x) 0) (hz : q x ∈ anchors) :
    ContDiffAt ℝ ∞ (fun y ↦ numeratorFactor (t y) (q y)) x := by
  have g : ContDiffAt ℝ ∞ (fun y ↦ chartMetric (t y) 0 (q y).1 0) x :=
    smooth_chartMetric ht contDiffAt_const hq.fst contDiffAt_const hz.1
  have W := smooth_angularGamma ht hq h hz
  have hu := (smooth_U _).comp x hq
  have hv := (smooth_V _).comp x hq
  have uu := (W.clm_apply hu).clm_apply hu
  have uv := (W.clm_apply hu).clm_apply hv
  have vv := (W.clm_apply hv).clm_apply hv
  exact (((smooth_angularTerm _).comp x hq).add ((g.clm_apply uv).clm_apply uv)).sub
    ((g.clm_apply uu).clm_apply vv)

theorem smooth_fixedFactor {s : ℝ} {z : Anchor} (hs : Admissible s 0) (hz : z ∈ anchors) :
    ContDiffAt ℝ ∞ (fun w : ℝ × Anchor ↦ fixedFactor w.1 w.2) (s, z) := by
  have ht : ContDiffAt ℝ ∞ Prod.fst (s, z) := contDiffAt_fst
  have hq : ContDiffAt ℝ ∞ Prod.snd (s, z) := contDiffAt_snd
  have h := smooth_numeratorFactor ht hq hs hz
  exact (contDiffAt_const.mul h).div (smooth_torusArea ht hq hz) (torusArea_pos hs hz).ne'

end Hopf.Ambient.Deformation
