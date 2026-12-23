import Hopf.NormalFamily

/-!
# The second variation of products of lowered accelerations
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

abbrev DoubleDual := Dual →L[ℝ] ℝ
scoped instance doubleGroup : NormedAddCommGroup DoubleDual := inferInstance
scoped instance doubleSpace : NormedSpace ℝ DoubleDual := inferInstance

abbrev Cometric := Dual →L[ℝ] DoubleDual
scoped instance dualMetricGroup : NormedAddCommGroup Cometric := inferInstance
scoped instance dualMetricSpace : NormedSpace ℝ Cometric := inferInstance

def pairing (M : Metric) : Cometric :=
  ((ContinuousLinearMap.apply ℝ ℝ).comp M.inverse).flip

theorem pairing_apply (M : Metric) (a b : Dual) : pairing M a b = a (M.inverse b) := rfl

variable {M P Q : Tensor} {x : Param}

def raised (M P Q : Tensor) (x : Param) (s : Change) :=
  pairing (metricValue M P Q x s)

theorem Adapted.smooth_raised (h : Adapted M x) (hp : Regular P x) (hq : Regular Q x) :
    ContDiffAt ℝ ∞ (raised M P Q x) 0 := by
  have hm := smooth_metricValue h.toRegular hp hq
  have hi : (metricValue M P Q x 0).IsInvertible := by simpa using h.invertible
  have hinv := hi.contDiffAt_map_inverse.comp 0 hm
  apply smooth_operator
  apply smooth_operator
  simp only [raised, pairing_apply]
  exact contDiffAt_fst.snd.clm_apply (hinv.fst'.fst'.clm_apply contDiffAt_snd)

theorem Adapted.raised_zero (h : Adapted M x) (P Q : Tensor)
    (a b : Dual) (hb : ∀ i, b (hor i) = 0) :
    raised M P Q x 0 a b =
      a.comp ver ((coeff M x).B.inverse (b.comp ver)) := by
  rw [raised, metricValue_zero, pairing_apply, h.inverse_vertical hb]
  rfl

section Product

variable {A : Change → Cometric} {f g : Change → Dual}

theorem first_zero_product (hA : ContDiffAt ℝ ∞ A 0) (hf : ContDiffAt ℝ ∞ f 0)
    (hg : ContDiffAt ℝ ∞ g 0) (zf : f 0 = 0) (zg : g 0 = 0) (a : Change) :
    d a (fun s ↦ A s (f s) (g s)) 0 = 0 := by
  have h := (hA.differentiableAt (by simp)).hasFDerivAt
  have k := (hf.differentiableAt (by simp)).hasFDerivAt
  have l := (hg.differentiableAt (by simp)).hasFDerivAt
  exact (DFunLike.congr_fun ((h.clm_apply k).clm_apply l).fderiv a).trans (by simp [zf, zg])

theorem second_zero_product (hA : ContDiffAt ℝ ∞ A 0) (hf : ContDiffAt ℝ ∞ f 0)
    (hg : ContDiffAt ℝ ∞ g 0) (zf : f 0 = 0) (zg : g 0 = 0) (a b : Change) :
    d a (d b (fun s ↦ A s (f s) (g s))) 0 =
      A 0 (d a f 0) (d b g 0) + A 0 (d b f 0) (d a g 0) := by
  let l := combine a b
  have hm := (hA.clm_apply hf).clm_apply hg
  have sl {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {Y : Change → T}
      (hY : ContDiffAt ℝ ∞ Y 0) : ContDiffAt ℝ ∞ (Y ∘ l) 0 := by
    have v : ContDiffAt ℝ ∞ Y (l 0) := by rwa [map_zero]
    exact v.comp _ l.contDiff.contDiffAt
  have he := mixed_slice hm l eU eV
  have r := mixed_bilinear (sl hA) (sl hf) (sl hg) (by simp [zf]) (by simp [zg]) eU eV
  rw [diff_slice hf, diff_slice hf, diff_slice hg, diff_slice hg] at r
  simpa only [l, combine_u, combine_v, Function.comp_apply, map_zero] using he.symm.trans r

end Product

end Hopf.Ambient.Normal
