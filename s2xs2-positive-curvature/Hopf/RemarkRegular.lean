import Hopf.RemarkMetrics

/-!
# Regularity of the auxiliary tensor paths
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Cheeger.Parametric

structure Regular (g : Auxiliary.Field) : Prop where
  smooth : ∀ (t : ℝ) (p : E), unitSphereProduct p → ContDiffAt ℝ ∞ (Function.uncurry g) (t, p)
  symm : ∀ (t : ℝ) (p : E), unitSphereProduct p → Symmetric (g t p)
  zero : g 0 = half

section Smooth

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X} {p V W : X → E}

private theorem smooth_half (hp : ContDiffAt ℝ ∞ p x) :
    ContDiffAt ℝ ∞ (fun y ↦ half (p y)) x :=
  (contDiffAt_const (c := (1/2 : ℝ))).smul
    (smooth_metric contDiffAt_const hp (by norm_num : (0 : ℝ) ≤ 1))

private theorem smooth_outer {α β : X → Covector}
    (hα : ContDiffAt ℝ ∞ α x) (hβ : ContDiffAt ℝ ∞ β x) :
    ContDiffAt ℝ ∞ (fun y ↦ (α y).smulRight (β y)) x := by
  apply smooth_operator
  exact (hα.fst'.clm_apply contDiffAt_snd).smul hβ.fst'

private theorem smooth_symProd (hp : ContDiffAt ℝ ∞ p x)
    (hV : ContDiffAt ℝ ∞ V x) (hW : ContDiffAt ℝ ∞ W x) :
    ContDiffAt ℝ ∞ (fun y ↦ symProd (p y) (V y) (W y)) x := by
  have hα := (smooth_half hp).clm_apply hV
  have hβ := (smooth_half hp).clm_apply hW
  exact (contDiffAt_const (c := (1/2 : ℝ))).smul ((smooth_outer hα hβ).add (smooth_outer hβ hα))

private theorem smooth_mode (a : Vec) (hp : ContDiffAt ℝ ∞ p x) :
    ContDiffAt ℝ ∞ (fun y ↦ mode a (p y)) x := by
  unfold mode rotateX rotateY
  apply ContDiffAt.add <;> apply smooth_symProd hp <;> fun_prop

private theorem smooth_bend (J : E →L[ℝ] E) (hp : ContDiffAt ℝ ∞ p x) :
    ContDiffAt ℝ ∞ (fun y ↦ bendModes J (p y)) x := by
  apply (smooth_mode eA hp).add
  apply smooth_operator
  apply smooth_operator
  have h := smooth_mode eB (J.contDiff.contDiffAt.comp x hp)
  exact (h.fst'.fst'.clm_apply (J.contDiff.contDiffAt.comp _ contDiffAt_snd.fst')).clm_apply
    (J.contDiff.contDiffAt.comp _ contDiffAt_snd)

private theorem smooth_rotationSq (a : Vec) (hp : ContDiffAt ℝ ∞ p x) :
    ContDiffAt ℝ ∞ (fun y ↦ rotationSq a (p y)) x := by
  have hα := (smooth_half hp).clm_apply (smooth_orbit hp (contDiffAt_const (c := a)))
  exact smooth_outer hα hα

private theorem smooth_correction {f : ℝ → ℝ} (hf : ∀ c, |c| ≤ 1 → ContDiffAt ℝ ∞ f c)
    (hp : ContDiffAt ℝ ∞ p x) (hx : unitSphereProduct (p x)) :
    ContDiffAt ℝ ∞ (fun y ↦ correction f (p y)) x := by
  have hc := smooth_dot hp.fst hp.snd
  have hd : (8 : ℝ) ≤ 9 - (dot (p x).1 (p x).2)^2 := eight_le_denominator _ hx
  have h : |dot (p x).1 (p x).2| ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mp (by linarith)
  have hpos := (hf _ h).comp x hc
  have hneg := (hf _ (by simpa only [abs_neg] using h)).comp x hc.neg
  exact (hpos.smul (smooth_rotationSq eA hp)).add (hneg.smul (smooth_rotationSq eB hp))

private theorem smooth_wulleCorrection (c : ℝ) (hc : |c| ≤ 1) :
    ContDiffAt ℝ ∞ wulleCorrection c := by
  have h : 8 * (2 - c) ≠ 0 := by linarith [(abs_le.mp hc).2]
  unfold wulleCorrection
  fun_prop (disch := assumption)

private theorem smooth_directCorrection (c : ℝ) (hc : |c| ≤ 1) :
    ContDiffAt ℝ ∞ directCorrection c := by
  have h : 4 * (2 - c) ≠ 0 := by linarith [(abs_le.mp hc).2]
  unfold directCorrection
  fun_prop (disch := assumption)

end Smooth

private theorem symm_add {A B : Form} (ha : Symmetric A) (hb : Symmetric B) :
    Symmetric (A + B) := fun u v ↦ congrArg₂ (· + ·) (ha u v) (hb u v)

private theorem symm_smul (s : ℝ) {A : Form} (ha : Symmetric A) :
    Symmetric (s • A) := fun u v ↦ congrArg (s * ·) (ha u v)

private theorem symm_mode (a : Vec) (p : E) : Symmetric (mode a p) := by
  have hs (V W : E) : Symmetric (symProd p V W) := by
    intro u v
    simp only [symProd_apply]
    ring
  exact symm_add (hs _ _) (hs _ _)

private theorem symm_path (p : E) (J : E →L[ℝ] E) (f : ℝ → ℝ) (b c : ℝ) :
    Symmetric (half p + b • bendModes J p + c • correction f p) := by
  have hb : Symmetric (bendModes J p) :=
    symm_add (symm_mode eA p) (fun u v ↦ symm_mode eB (J p) (J u) (J v))
  have hs (a : Vec) : Symmetric (rotationSq a p) := fun u v ↦ mul_comm _ _
  have hc : Symmetric (correction f p) :=
    symm_add (symm_smul _ (hs _)) (symm_smul _ (hs _))
  exact symm_add (symm_add (symm_smul _ (metric_symm (by norm_num : (0 : ℝ) ≤ 1) p))
    (symm_smul b hb)) (symm_smul c hc)

theorem wulle_regular : Regular wulle where
  smooth t p hp := by
    have h := contDiffAt_snd (𝕜 := ℝ) (n := ∞) (p := (t, p))
    have ht := contDiffAt_fst (𝕜 := ℝ) (n := ∞) (p := (t, p))
    exact ((smooth_half h).add (ht.smul (smooth_bend antipodeY h))).add
      ((contDiffAt_const.mul (ht.pow 2)).smul (smooth_correction smooth_wulleCorrection h hp))
  symm _ p _ := symm_path p _ _ _ _
  zero := wulle_zero

theorem direct_regular : Regular direct where
  smooth t p hp := by
    have h := contDiffAt_snd (𝕜 := ℝ) (n := ∞) (p := (t, p))
    have ht := contDiffAt_fst (𝕜 := ℝ) (n := ∞) (p := (t, p))
    exact ((smooth_half h).add ((contDiffAt_const.mul ht).smul (smooth_bend antipodeX h))).add
      ((contDiffAt_const.mul (ht.pow 2)).smul (smooth_correction smooth_directCorrection h hp))
  symm _ p _ := symm_path p _ _ _ _
  zero := direct_zero

end Hopf.Ambient.Reduction.Auxiliary
