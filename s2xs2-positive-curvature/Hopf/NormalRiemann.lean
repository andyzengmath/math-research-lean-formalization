import Hopf.NormalTrace

/-!
# Curvature of a metric in the four-dimensional product chart

Raising the first-kind Christoffel covector gives the coordinate connection.
Its curvature commutator splits into two contractions and a metric Hessian term.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

/-- Christoffel symbol of the second kind on constant coordinate fields. -/
def gamma4 (M : Tensor) (p a b : Space) : Space :=
  (M p).inverse (lowered a b (fderiv ℝ M p))

/-- Curvature commutator on constant coordinate fields. -/
def riemann (M : Tensor) (p i j k : Space) : Space :=
  d i (fun y ↦ gamma4 M y j k) p - d j (fun y ↦ gamma4 M y i k) p +
    gamma4 M p i (gamma4 M p j k) - gamma4 M p j (gamma4 M p i k)

variable {M : Tensor} {p : Space}

private theorem first_symmetric (hm : DifferentiableAt ℝ M p)
    (hs : ∀ᶠ y in 𝓝 p, sym (M y)) (i : Space) : sym (fderiv ℝ M p i) := by
  change sym (d i M p)
  intro a b
  have comp (u v : Space) : d i (fun y ↦ M y u v) p = d i M p u v := by
    have h := (hm.hasFDerivAt.clm_apply (hasFDerivAt_const u p)).clm_apply
      (hasFDerivAt_const v p)
    exact (DFunLike.congr_fun h.fderiv i).trans (by simp [d])
  rw [← comp, ← comp b a]
  exact d_congr (hs.mono fun _ hy ↦ hy a b) i

private theorem second_symmetric (hm : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ M y)
    (hs : ∀ᶠ y in 𝓝 p, sym (M y)) (i j : Space) :
    sym (fderiv ℝ (fderiv ℝ M) p i j) := by
  rw [← d_d hm.self_of_nhds]
  apply first_symmetric ((smooth_d hm.self_of_nhds j).differentiableAt (by simp))
  filter_upwards [hm, hs.eventually_nhds] with y hy hsy
  exact first_symmetric (hy.differentiableAt (by simp)) hsy j

theorem gamma4_lower (hi : (M p).IsInvertible) (a b : Space) :
    M p (gamma4 M p a b) = lowered a b (fderiv ℝ M p) :=
  hi.self_apply_inverse _

/-- Torsion freeness on constant coordinate fields. -/
theorem gamma4_symm (hm : DifferentiableAt ℝ M p) (hs : ∀ᶠ y in 𝓝 p, sym (M y))
    (a b : Space) : gamma4 M p a b = gamma4 M p b a := by
  unfold gamma4
  congr 1
  apply ContinuousLinearMap.ext
  intro c
  rw [lowered_apply, lowered_apply, first_symmetric hm hs c a b, add_comm]

/-- Metric compatibility on constant coordinate fields. -/
theorem gamma4_compatible (hm : DifferentiableAt ℝ M p) (hs : ∀ᶠ y in 𝓝 p, sym (M y))
    (hi : (M p).IsInvertible) (a b c : Space) :
    fderiv ℝ M p a b c = M p (gamma4 M p a b) c + M p b (gamma4 M p a c) := by
  rw [hs.self_of_nhds b, gamma4_lower hi, gamma4_lower hi, lowered_apply, lowered_apply,
    first_symmetric hm hs a c b]
  ring

/-- Differentiate the lowering identity on the open set where the metric is invertible. -/
private theorem derivative_gamma4_lower (hm : ContDiffAt ℝ ∞ M p) (hi : (M p).IsInvertible)
    (a v w b : Space) :
    M p (d a (fun y ↦ gamma4 M y v w) p) b + fderiv ℝ M p a (gamma4 M p v w) b =
      lowered v w (fderiv ℝ (fderiv ℝ M) p a) b := by
  have hC : ContDiffAt ℝ ∞ (fderiv ℝ M) p := hm.fderiv_right (by simp)
  have hg : ContDiffAt ℝ ∞ (fun y ↦ gamma4 M y v w) p :=
    (hi.contDiffAt_map_inverse.comp p hm).clm_apply
      ((lowered v w).contDiff.contDiffAt.comp p hC)
  have hp := (hm.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hg.differentiableAt (by simp)).hasFDerivAt
  have hl := (lowered v w).hasFDerivAt.comp p (hC.differentiableAt (by simp)).hasFDerivAt
  have he : (fun y ↦ M y (gamma4 M y v w)) =ᶠ[𝓝 p] fun y ↦ lowered v w (fderiv ℝ M y) :=
    (hm.continuousAt.eventually hi.eventually_nhds).mono fun _ hy ↦ gamma4_lower hy v w
  have h := DFunLike.congr_fun (hp.unique (hl.congr_of_eventuallyEq he)) a
  simpa [d] using DFunLike.congr_fun h b

/-- The metric contraction of the curvature commutator, in the chosen sign convention. -/
theorem riemann_numerator (hm : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ M y)
    (hs : ∀ᶠ y in 𝓝 p, sym (M y)) (hi : (M p).IsInvertible) (i j : Space) :
    let A := M p
    let C := fderiv ℝ M p
    let R := fderiv ℝ (fderiv ℝ M) p
    let uv := lowered i j C
    A (riemann M p i j j) i = uv (A.inverse uv) - lowered i i C (A.inverse (lowered j j C)) -
      1 / 2 * secondPart R i j := by
  let B := gamma4 M p
  let R := fderiv ℝ (fderiv ℝ M) p
  have hg := hm.self_of_nhds
  have hd := hg.differentiableAt (by simp)
  have torsion : B j i = B i j := gamma4_symm hd hs j i
  have compat (a b c : Space) :
      fderiv ℝ M p a b c = M p (B a b) c + M p b (B a c) := gamma4_compatible hd hs hi a b c
  have h₁ := derivative_gamma4_lower hg hi i j j i
  have h₂ := derivative_gamma4_lower hg hi j i j i
  change M p _ i + fderiv ℝ M p i (B j j) i = lowered j j (R i) i at h₁
  change M p _ i + fderiv ℝ M p j (B i j) i = lowered i j (R j) i at h₂
  rw [compat, hs.self_of_nhds (B j j) (B i i), lowered_apply] at h₁
  rw [compat, torsion, lowered_apply] at h₂
  have swapFirst : R j i = R i j := hg.isSymmSndFDerivAt (by simp) j i
  have swapLast : R i j j i = R i j i j := second_symmetric hm hs i j j i
  rw [swapFirst] at h₂
  rw [swapLast] at h₁ h₂
  change M p (riemann M p i j j) i =
    lowered i j _ (B i j) - lowered i i _ (B j j) - 1 / 2 * secondPart R i j
  rw [← gamma4_lower hi i j, ← gamma4_lower hi i i]
  simp only [riemann, map_sub, map_add, sub_apply, add_apply, secondPart]
  change M p _ i - M p _ i + M p (B i (B j j)) i - M p (B j (B i j)) i =
    M p (B i j) (B i j) - M p (B i i) (B j j) - 1 / 2 * _
  linear_combination h₁ - h₂

end Hopf.Ambient.Normal
