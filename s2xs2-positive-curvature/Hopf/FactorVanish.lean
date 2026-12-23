import Hopf.EquatorialFactor

/-!
# Equatorial first jet of the fourth-order factor

The intrinsic part is quadratic in the two labels. The extrinsic part
pairs angular symbols that vanish together. This proves vanishing of
the full ambient differential of the quotient at zero tilt.
-/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Deformation

attribute [local irreducible] chartMetric angularGamma

private def ZeroJet (f : Anchor → ℝ) (z : Anchor) : Prop :=
  f z = 0 ∧ HasFDerivAt f (0 : Anchor →L[ℝ] ℝ) z

private theorem ZeroJet.mul {f g : Anchor → ℝ} {z : Anchor} (hf : ZeroJet f z)
    (hg : ContDiffAt ℝ ∞ g z) : ZeroJet (fun w ↦ f w * g w) z :=
  ⟨by simp [hf.1], by
    simpa only [hf.1, zero_smul, smul_zero, add_zero] using
      hf.2.fun_mul (hg.differentiableAt (by simp)).hasFDerivAt⟩

private theorem ZeroJet.sq {f : Anchor → ℝ} {z : Anchor} (hf : ContDiffAt ℝ ∞ f z)
    (hz : f z = 0) : ZeroJet (fun w ↦ (f w)^2) z := by
  have h := (hf.differentiableAt (by simp)).hasFDerivAt
  exact ⟨by simp [hz], by simpa only [pow_two, hz, zero_smul, add_zero] using h.fun_mul h⟩

private theorem ZeroJet.add {f g : Anchor → ℝ} {z : Anchor} (hf : ZeroJet f z)
    (hg : ZeroJet g z) : ZeroJet (fun w ↦ f w + g w) z :=
  ⟨by simp [hf.1, hg.1], by simpa only [add_zero] using hf.2.fun_add hg.2⟩

private theorem ZeroJet.sub {f g : Anchor → ℝ} {z : Anchor} (hf : ZeroJet f z)
    (hg : ZeroJet g z) : ZeroJet (fun w ↦ f w - g w) z :=
  ⟨by simp [hf.1, hg.1], by simpa only [sub_zero] using hf.2.fun_sub hg.2⟩

private theorem pair_zero_jet {G : Anchor → Form} {u v : Anchor → E} {z : Anchor}
    (h : ContDiffAt ℝ ∞ G z) (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z)
    (a : u z = 0) (b : v z = 0) : ZeroJet (fun w ↦ G w (u w) (v w)) z := by
  have d := (h.clm_apply hu).differentiableAt (by simp)
  have e := hv.differentiableAt (by simp)
  refine ⟨by simp [b], ?_⟩
  simpa only [a, b, map_zero, zero_apply, ContinuousLinearMap.zero_comp, add_zero] using
    d.hasFDerivAt.clm_apply e.hasFDerivAt

private theorem angular_zero_jet {z : Anchor} (h : tiltSq z = 0) :
    ZeroJet (fun w : Anchor ↦ angularTerm w.1 w.2) z := by
  obtain ⟨a, b⟩ := tilt_zero h
  have f (e : V3 ℝ) : ContDiffAt ℝ ∞ (fun w : Anchor ↦ dot e w.2) z :=
    smooth_dot contDiffAt_const contDiffAt_snd
  have g : ContDiffAt ℝ ∞ (fun w : Anchor ↦ dot w.1.1 w.1.2) z :=
    smooth_dot contDiffAt_fst.fst contDiffAt_fst.snd
  have k (x : ℝ) : ContDiffAt ℝ ∞ intrinsic x := by unfold intrinsic; fun_prop
  exact ((ZeroJet.sq (f eA) a).mul ((k _).comp _ g)).add
    ((ZeroJet.sq (f eB) b).mul ((k _).comp _ g.neg))

theorem fixedFactor_equator {t : ℝ} {z : Anchor} (ht : Admissible t 0)
    (hz : z ∈ anchors) (h : tiltSq z = 0) :
    fixedFactor t z = 0 ∧ fderiv ℝ (fixedFactor t) z = 0 := by
  have g : ContDiffAt ℝ ∞ (fun w : Anchor ↦ chartMetric t 0 w.1 0) z :=
    smooth_chartMetric contDiffAt_const contDiffAt_const contDiffAt_fst contDiffAt_const hz.1
  have W : ContDiffAt ℝ ∞ (fun w : Anchor ↦ angularGamma t w.1) z :=
    smooth_angularGamma contDiffAt_const contDiffAt_id ht hz
  have uu := (W.clm_apply (smooth_U z)).clm_apply (smooth_U z)
  have uv := (W.clm_apply (smooth_U z)).clm_apply (smooth_V z)
  have vv := (W.clm_apply (smooth_V z)).clm_apply (smooth_V z)
  obtain ⟨a, b, c⟩ := equator_symbols ht hz h
  have hn : ZeroJet (numeratorFactor t) z :=
    ((angular_zero_jet h).add (pair_zero_jet g uv uv b b)).sub (pair_zero_jet g uu vv a c)
  have ha : ContDiffAt ℝ ∞ (torusArea t) z := smooth_torusArea contDiffAt_const contDiffAt_id hz
  have he : ZeroJet (fixedFactor t) z := by
    have k := hn.mul ((contDiffAt_const (c := (18 : ℝ))).div ha (torusArea_pos ht hz).ne')
    have eq : fixedFactor t = fun w ↦ numeratorFactor t w * (18 / torusArea t w) := by
      funext w
      unfold fixedFactor
      ring
    rw [eq]
    exact k
  exact ⟨he.1, he.2.fderiv⟩

end Hopf.Ambient.Deformation
