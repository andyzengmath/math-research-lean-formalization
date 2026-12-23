import Hopf.RemarkDifferentiation
import Hopf.RemarkChart

/-!
# Plane curvature on the full common interval
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

variable {g : Auxiliary.Field} {b t : ℝ}

def Valid (g : Auxiliary.Field) (b : ℝ) : Prop :=
  ∀ t : ℝ, |t| < b → ∀ p : E, unitSphereProduct p → Positive (chartOf g t p 0)

theorem Regular.radius (hg : Regular g) :
    ∃ b : ℝ, Window directions b ∧ Valid g b := by
  obtain ⟨r,h⟩ := directions_normal.radius
  obtain ⟨ρ,hρ,hg'⟩ := hg.positive
  exact ⟨min r ρ,⟨lt_min h.size hρ,fun t ht ↦ h.metric t (lt_min_iff.mp ht).1,
    fun z v hv ↦ h.valid z v (lt_min_iff.mp hv).1⟩,
    fun t ht ↦ hg' t (lt_min_iff.mp ht).2⟩

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : X} {s : X → ℝ} {p : X → E}

theorem Regular.joint (h : Regular g) (hs : ContDiffAt ℝ ∞ s x)
    (hp : ContDiffAt ℝ ∞ p x) (hu : unitSphereProduct (p x)) :
    ContDiffAt ℝ ∞ (Function.uncurry fun y ↦ chartOf g (s y) (p y)) (x,(0:E)) :=
  h.smooth_chart hs.fst' hp.fst' contDiffAt_snd hu

attribute [local irreducible] areaRatio secOf representative chartOf

theorem Regular.frame (h : Regular g) (x : Frame ℝ) (t : ℝ) :
    secOf g (plane x) t = frameSec g t x :=
  secOf_frame (h.chart_symm t) (h.chart_smooth t) x

theorem Regular.scale_frame (h : Regular g) (x : Frame ℝ) (t : ℝ) :
    areaRatio g (plane x) t = frameArea g t (columns x) / frameArea g 0 (columns x) :=
  frame_area_ratio (fun s p hp ↦ h.chart_symm s p hp 0) x t

theorem Regular.smooth_sec (h : Regular g) (hv : Valid g b) : Smooth (secOf g) b := by
  intro y t ht
  let x := (columns y,t)
  let H (q : Columns × ℝ) := chartOf g q.2 q.1.1
  have A : ContDiffAt ℝ ∞ (Function.uncurry H) (x,(0:E)) :=
    h.joint contDiffAt_snd contDiffAt_fst.fst y.hp
  refine ⟨fun q ↦ ratio (H q) q.1.2.1 q.1.2.2,?_,fun z s ↦ (h.frame z s).symm⟩
  exact smooth_ratio A contDiffAt_fst.snd.fst contDiffAt_fst.snd.snd
    (h.chart_symm t y.p y.hp 0) (hv t ht _ y.hp) y.independent

theorem Regular.smooth_scale (h : Regular g) (b : ℝ) : Smooth (areaRatio g) b := by
  intro y t _
  let x := (columns y,t)
  have ha : ContDiffAt ℝ ∞ (fun q : Columns × ℝ ↦ frameArea g q.2 q.1) x :=
    smooth_area (h.joint contDiffAt_snd contDiffAt_fst.fst y.hp)
      contDiffAt_fst.snd.fst contDiffAt_fst.snd.snd
  have h₀ : ContDiffAt ℝ ∞ (fun q : Columns × ℝ ↦ frameArea g 0 q.1) x :=
    smooth_area (h.joint contDiffAt_const contDiffAt_fst.fst y.hp)
      contDiffAt_fst.snd.fst contDiffAt_fst.snd.snd
  exact ⟨_,ha.div h₀ (h.initial_area y).ne',fun z s ↦ (h.scale_frame z s).symm⟩

theorem Regular.frame_area_pos (h : Regular g) (hv : Valid g b) (ht : |t| < b)
    (x : Frame ℝ) : 0 < frameArea g t (columns x) :=
  areaSq_pos _ (h.chart_symm t x.p x.hp 0) (hv t ht x.p x.hp) _ _ x.independent

theorem Regular.fixed (h : Regular g) (hv : Valid g b) (hb : 0 < b) :
    Start (fixedArea g) b ∧ Scale b (secOf g) (areaRatio g) (fixedArea g) := by
  have hs := h.smooth_sec hv
  have hm := h.smooth_scale b
  refine ⟨⟨hm.mul hs,1,zero_lt_one,?_⟩,
    ⟨hs,hm.continuous (by simpa using hb),?_,fun _ _ _ ↦ rfl⟩⟩
  · intro P
    rw [fixedArea,h.initial_sec,h.initial_scale]
  · intro P
    rw [h.initial_scale]
    norm_num

theorem Regular.divided (h : Regular g) (hv : Valid g b) :
    Start (third g) b ∧ Scale b (secOf g) (fun _ _ ↦ 1/3) (third g) := by
  have hs := h.smooth_sec hv
  refine ⟨⟨?_,1/3,by norm_num,?_⟩,hs,fun _ ↦ continuousAt_const,fun _ ↦ by norm_num,?_⟩
  · intro y t ht
    obtain ⟨G,hG,hf⟩ := hs y t ht
    exact ⟨fun q ↦ G q / 3,hG.div_const _,fun x s ↦ congrArg (· / 3) (hf x s)⟩
  · intro P
    rw [third,h.initial_sec]
    ring
  · intro P s _
    rw [third]
    ring

end Hopf.Ambient.Reduction.Auxiliary
