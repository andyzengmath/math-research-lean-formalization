import Hopf.NormalRiemann

/-!
# Curvature under a connection-preserving map in four dimensions
-/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

open Normal Surface

private abbrev EndSpace := Space →L[ℝ] Space
private abbrev Symbols := Space →L[ℝ] EndSpace

/-- Bundle the two vector slots of the coordinate connection. -/
private def symbols (M : Tensor) (p : Space) : Symbols :=
  let C := fderiv ℝ M p
  let swap := (ContinuousLinearMap.flipₗᵢ ℝ Space Space ℝ).toContinuousLinearEquiv
  let low := (2 : ℝ)⁻¹ • (C + C.flip - swap.toContinuousLinearMap.comp C.flip)
  (ContinuousLinearMap.compL ℝ Space Dual Space (M p).inverse).comp low

private theorem symbols_apply (M : Tensor) (p a b : Space) :
    symbols M p a b = gamma4 M p a b := rfl

private theorem smooth_symbols {M : Tensor} {p : Space} (hm : ContDiffAt ℝ ∞ M p)
    (hi : (M p).IsInvertible) : ContDiffAt ℝ ∞ (symbols M) p := by
  have inv : ContDiffAt ℝ ∞ (fun x ↦ (M x).inverse) p := hi.contDiffAt_map_inverse.comp p hm
  have hC : ContDiffAt ℝ ∞ (fderiv ℝ M) p := hm.fderiv_right (by simp)
  have flipped : ContDiffAt ℝ ∞ (fun x ↦ (fderiv ℝ M x).flip) p :=
    (ContinuousLinearMap.flipₗᵢ ℝ Space Space Dual).toContinuousLinearEquiv.contDiff.contDiffAt.comp
      p hC
  let swap := (ContinuousLinearMap.flipₗᵢ ℝ Space Space ℝ).toContinuousLinearEquiv
  have perm : ContDiffAt ℝ ∞ (fun x ↦ swap.toContinuousLinearMap.comp (fderiv ℝ M x).flip) p :=
    contDiffAt_const.clm_comp flipped
  have low := ((hC.add flipped).sub perm).const_smul (2 : ℝ)⁻¹
  have raise : ContDiffAt ℝ ∞
      (fun x ↦ ContinuousLinearMap.compL ℝ Space Dual Space (M x).inverse) p := by
    apply smooth_operator
    exact inv.fst'.clm_comp contDiffAt_snd
  exact raise.clm_comp low

private theorem riemann_eq {M : Tensor} {p : Space}
    (hm : DifferentiableAt ℝ (symbols M) p) (a b c : Space) :
    riemann M p a b c =
      d a (symbols M) p b c - d b (symbols M) p a c +
        symbols M p a (symbols M p b c) - symbols M p b (symbols M p a c) := by
  have fixed (u v w : Space) : d u (fun x ↦ gamma4 M x v w) p = d u (symbols M) p v w := by
    have h := (hm.hasFDerivAt.clm_apply (hasFDerivAt_const v p)).clm_apply
      (hasFDerivAt_const w p)
    exact (DFunLike.congr_fun h.fderiv u).trans (by simp [d])
  simp only [riemann, fixed, symbols_apply]

private abbrev jacobian (f : Space → Space) := fderiv ℝ f
private abbrev transitionSecond (f : Space → Space) := fderiv ℝ (jacobian f)

/-- Differentiate one component of the connection-preservation identity. -/
private theorem derivative_change {A B : Space → Symbols} {f : Space → Space} {p : Space}
    (ha : DifferentiableAt ℝ A p) (hb : DifferentiableAt ℝ B (f p)) (hf : ContDiffAt ℝ ∞ f p)
    (he : ∀ᶠ x in 𝓝 p, ∀ j k, jacobian f x (A x j k) =
      transitionSecond f x j k + B (f x) (jacobian f x j) (jacobian f x k)) (i j k : Space) :
    let F := jacobian f p
    let H := transitionSecond f p
    F (d i A p j k) + H i (A p j k) =
      fderiv ℝ (transitionSecond f) p i j k + (B (f p) (F j) (H i k) +
        (B (f p) (H i j) (F k) + d (F i) B (f p) (F j) (F k))) := by
  have hF : ContDiffAt ℝ ∞ (jacobian f) p := hf.fderiv_right (by simp)
  have hF' := (hF.differentiableAt (by simp)).hasFDerivAt
  have hH : ContDiffAt ℝ ∞ (transitionSecond f) p := hF.fderiv_right (by simp)
  have fixed (v : Space) := hasFDerivAt_const (𝕜 := ℝ) v p
  have lhs := hF'.clm_apply ((ha.hasFDerivAt.clm_apply (fixed j)).clm_apply (fixed k))
  have hH' := (hH.differentiableAt (by simp)).hasFDerivAt
  have rhs₁ := (hH'.clm_apply (fixed j)).clm_apply (fixed k)
  have comp := hb.hasFDerivAt.comp p (hf.differentiableAt (by simp)).hasFDerivAt
  have rhs₂ := (comp.clm_apply (hF'.clm_apply (fixed j))).clm_apply (hF'.clm_apply (fixed k))
  have eq := lhs.unique ((rhs₁.add rhs₂).congr_of_eventuallyEq (he.mono fun _ hx ↦ hx j k))
  simpa [d, jacobian, transitionSecond] using DFunLike.congr_fun eq i

/-- A smooth connection-preserving map intertwines the coordinate curvature commutators. -/
theorem riemann_change {M N : Normal.Tensor} {f : Normal.Space → Normal.Space} {p : Normal.Space}
    (hm : ContDiffAt ℝ ∞ M p) (hn : ContDiffAt ℝ ∞ N (f p)) (hf : ContDiffAt ℝ ∞ f p)
    (hi : (M p).IsInvertible) (hj : (N (f p)).IsInvertible)
    (he : ∀ᶠ x in 𝓝 p, ∀ i j, fderiv ℝ f x (Normal.gamma4 M x i j) =
      fderiv ℝ (fderiv ℝ f) x i j + Normal.gamma4 N (f x) (fderiv ℝ f x i) (fderiv ℝ f x j))
    (i j k : Normal.Space) :
    fderiv ℝ f p (Normal.riemann M p i j k) =
      Normal.riemann N (f p) (fderiv ℝ f p i) (fderiv ℝ f p j) (fderiv ℝ f p k) := by
  let A := symbols M
  let B := symbols N
  let F := jacobian f p
  let H := transitionSecond f p
  have ha := (smooth_symbols hm hi).differentiableAt (by simp)
  have hb := (smooth_symbols hn hj).differentiableAt (by simp)
  have conn (u v : Space) : F (A p u v) = H u v + B (f p) (F u) (F v) := he.self_of_nhds u v
  have deriv (u v : Space) := derivative_change (A := A) (B := B) ha hb hf he u v k
  have h₂ : H j i = H i j := hf.isSymmSndFDerivAt (by simp) j i
  have jac : ContDiffAt ℝ ∞ (jacobian f) p := hf.fderiv_right (by simp)
  have h₃ : fderiv ℝ (transitionSecond f) p j i = fderiv ℝ (transitionSecond f) p i j :=
    jac.isSymmSndFDerivAt (by simp) j i
  rw [riemann_eq ha, riemann_eq hb]
  simp only [map_sub, map_add]
  change F (d i A p j k) - F (d j A p i k) + F (A p i (A p j k)) - F (A p j (A p i k)) = _
  rw [conn i (A p j k), conn j (A p i k), conn j k, conn i k, map_add, map_add]
  rw [eq_sub_of_add_eq (deriv i j), eq_sub_of_add_eq (deriv j i), h₂, h₃]
  abel

end Hopf.Ambient.Cheeger.Parametric
