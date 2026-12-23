import Hopf.NormalGraph

/-!
# First and mixed derivatives of evaluations
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

variable {W F H : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

section Product

variable {A : Param → W →L[ℝ] F} {f : Param → W} {p : Param}

theorem diff_apply (hA : DifferentiableAt ℝ A p) (hf : DifferentiableAt ℝ f p) (a : Param) :
    d a (fun s ↦ A s (f s)) p = A p (d a f p) + d a A p (f p) :=
  DFunLike.congr_fun (hA.hasFDerivAt.clm_apply hf.hasFDerivAt).fderiv a

theorem diff_add {f g : Param → F} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (a : Param) :
    d a (fun s ↦ f s + g s) p = d a f p + d a g p :=
  DFunLike.congr_fun (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv a

theorem mixed_apply (hA : ContDiffAt ℝ ∞ A p) (hf : ContDiffAt ℝ ∞ f p) (a b : Param) :
    d a (d b (fun s ↦ A s (f s))) p =
      A p (d a (d b f) p) + d a A p (d b f p) +
        (d b A p (d a f p) + d a (d b A) p (f p)) := by
  have he := ((eventually_diff hA).and (eventually_diff hf)).mono
    (fun _ hx ↦ diff_apply hx.1 hx.2 b)
  have ha := hA.differentiableAt (by simp)
  have h := hf.differentiableAt (by simp)
  have had := (smooth_d hA b).differentiableAt (by simp)
  have hd := (smooth_d hf b).differentiableAt (by simp)
  rw [d_congr he, diff_add (ha.clm_apply hd) (had.clm_apply h), diff_apply ha hd, diff_apply had h]

/-- When both factors vanish, a variable bilinear form contributes only its value. -/
theorem mixed_bilinear {M : Param → W →L[ℝ] H →L[ℝ] F} {g : Param → H}
    (hM : ContDiffAt ℝ ∞ M p) (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p)
    (zf : f p = 0) (zg : g p = 0) (a b : Param) :
    d a (d b (fun s ↦ M s (f s) (g s))) p =
      M p (d a f p) (d b g p) + M p (d b f p) (d a g p) := by
  have hm := hM.differentiableAt (by simp)
  have hd := hf.differentiableAt (by simp)
  rw [mixed_apply (hM.clm_apply hf) hg, diff_apply hm hd, diff_apply hm hd]
  simp [zf, zg]

end Product

section Slice

theorem diff_shift (u : W) (v : Param →L[ℝ] W) (a : Param) :
    d a (fun s ↦ u + v s) = fun _ ↦ v a := by
  funext s
  exact DFunLike.congr_fun (v.hasFDerivAt.const_add u).fderiv a

theorem mixed_shift {A : W → F} {u : W} (h : ContDiffAt ℝ ∞ A u)
    (v : Param →L[ℝ] W) (a b : Param) :
    d a (d b (fun s ↦ A (u + v s))) 0 = fderiv ℝ (fderiv ℝ A) u (v a) (v b) := by
  have hs : ContDiffAt ℝ ∞ (fun s ↦ u + v s) 0 := contDiffAt_const.add v.contDiff.contDiffAt
  have hm : ContDiffAt ℝ ∞ A (u + v 0) := by simpa
  apply (dd_chain (P := fun s ↦ u + v s) hm hs a b).trans
  rw [diff_shift, diff_shift]
  simp [d]

theorem diff_slice {A : W → F} (h : ContDiffAt ℝ ∞ A 0) (v : Param →L[ℝ] W) (a : Param) :
    d a (A ∘ v) 0 = d (v a) A 0 := by
  rw [d_chain (by simpa using h.differentiableAt (by simp)) v.differentiableAt]
  simp [d]

theorem mixed_slice {A : W → F} (h : ContDiffAt ℝ ∞ A 0) (v : Param →L[ℝ] W) (a b : Param) :
    d a (d b (A ∘ v)) 0 = d (v a) (d (v b) A) 0 := by
  rw [d_d h]
  simpa [Function.comp_def] using mixed_shift h v a b

end Slice

end Hopf.Ambient.Normal
