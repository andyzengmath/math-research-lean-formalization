import Hopf.NormalAngular
import Hopf.NormalRegular

/-!
# Vanishing metric entries at the torus
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

variable {M P : Tensor} {x : Param}

theorem Regular.near (h : Regular M x) : ∀ᶠ y in 𝓝 x, Regular M y := by
  have hc := hor.continuous.continuousAt (x := x)
  filter_upwards [hc.eventually (eventually_eventually_nhds.mpr h.smooth),
    hc.eventually (eventually_eventually_nhds.mpr h.symmetric)] with y h₁ h₂
  exact ⟨h₁,h₂⟩

theorem diff_hor_entry {A : Tensor} (h : DifferentiableAt ℝ A (hor x)) (i : Param)
    (a b : Space) :
    d i (fun y ↦ A (hor y) a b) x = fderiv ℝ A (hor x) (hor i) a b := by
  have hd := h.hasFDerivAt.comp x hor.hasFDerivAt
  have hv := (hd.clm_apply (hasFDerivAt_const a _)).clm_apply (hasFDerivAt_const b _)
  exact (DFunLike.congr_fun hv.fderiv i).trans (by simp)

theorem TangentZero.horizontal (h : TangentZero P x) (i j k : Param) :
    fderiv ℝ P (hor x) (hor i) (hor j) (hor k) = 0 := by
  rw [← diff_hor_entry (h.smooth.self_of_nhds.differentiableAt (by simp))]
  change d i (restriction P j k) x = _
  rw [d_congr (g := fun _ ↦ 0) (h.vanish.mono fun _ h' ↦ h' j k)]
  simp [d]

theorem Adapted.mixed (h : Adapted M x) (i j z : Param) :
    fderiv ℝ M (hor x) (hor i) (hor j) (ver z) = 0 := by
  rw [← diff_hor_entry (h.smooth.self_of_nhds.differentiableAt (by simp))]
  rw [d_congr (g := fun _ ↦ 0) (h.orthogonal.mono fun _ h' ↦ h' j z)]
  simp [d]

theorem normal_derivative (h : Regular M x)
    (ho : ∀ᶠ y in 𝓝 x, ∀ i z, M (hor y) (hor i) (ver z) = 0)
    (hp : ∀ i j, lowered (hor i) (hor j) (fderiv ℝ M (hor x)) = 0) (z i j : Param) :
    fderiv ℝ M (hor x) (ver z) (hor i) (hor j) = 0 := by
  have he (k l : Param) : fderiv ℝ M (hor x) (hor k) (hor l) (ver z) = 0 := by
    rw [← diff_hor_entry (h.smooth.self_of_nhds.differentiableAt (by simp))]
    rw [d_congr (g := fun _ ↦ 0) (ho.mono fun _ h' ↦ h' l z)]
    simp [d]
  have r := DFunLike.congr_fun (hp i j) (ver z)
  rw [lowered_apply, he, he] at r
  change (_ : ℝ) = 0 at r
  linarith

theorem Adapted.normal (h : Adapted M x) (z i j : Param) :
    fderiv ℝ M (hor x) (ver z) (hor i) (hor j) = 0 :=
  normal_derivative h.toRegular h.orthogonal h.parallel.self_of_nhds z i j

theorem Adapted.second_normal (h : Adapted M x) (z i j k : Param) :
    fderiv ℝ (fderiv ℝ M) (hor x) (ver z) (hor i) (hor j) (hor k) = 0 := by
  have hm := h.smooth.self_of_nhds
  have hf := hm.fderiv_right (m := ∞) (by simp)
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt.comp x hor.hasFDerivAt
  have hv := ((hd.clm_apply (hasFDerivAt_const (ver z) _)).clm_apply
    (hasFDerivAt_const (hor j) _)).clm_apply (hasFDerivAt_const (hor k) _)
  have he : (fun y ↦ fderiv ℝ M (hor y) (ver z) (hor j) (hor k)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [h.near, eventually_eventually_nhds.mpr h.orthogonal, h.parallel] with y r o p
    exact normal_derivative r o p z j k
  have hx := d_congr he i
  rw [hm.isSymmSndFDerivAt (by simp) (ver z) (hor i)]
  have hf' : d i (fun y ↦ fderiv ℝ M (hor y) (ver z) (hor j) (hor k)) x =
      fderiv ℝ (fderiv ℝ M) (hor x) (hor i) (ver z) (hor j) (hor k) :=
    (DFunLike.congr_fun hv.fderiv i).trans (by simp)
  rw [hf'] at hx
  simpa [d] using hx

theorem Adapted.firstEntry_zero (h : Adapted M x) (w : Param → Param) (i j : Param) :
    firstEntry M w i j =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [h.near, eventually_eventually_nhds.mpr h.orthogonal, h.parallel] with y r o p
  simp only [firstEntry, normal_derivative r o p, r.symmetric.self_of_nhds (ver _),
    o.self_of_nhds, add_zero]

end Hopf.Ambient.Normal
