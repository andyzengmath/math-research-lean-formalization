import Hopf.NormalRiemann

/-!
# Coordinate change for the connection

The pullback metric identity near a point determines the transformation
of the coordinate Christoffel symbols at that point.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric
open Normal

/-- A smooth local isometry transports the coordinate connection, with the
Hessian of the coordinate change accounting for the moving vector slots. -/
theorem connection_change {M N : Normal.Tensor} {f : Normal.Space → Normal.Space}
    {p : Normal.Space}
    (hm : ContDiffAt ℝ ∞ M p) (hn : ContDiffAt ℝ ∞ N (f p))
    (hf : ContDiffAt ℝ ∞ f p)
    (hs : ∀ᶠ x in 𝓝 (f p), Normal.sym (N x))
    (hi : (M p).IsInvertible) (hj : (N (f p)).IsInvertible)
    (hl : Function.Surjective (fderiv ℝ f p))
    (he : ∀ᶠ x in 𝓝 p, ∀ u v, M x u v = N (f x) (fderiv ℝ f x u) (fderiv ℝ f x v))
    (i j : Normal.Space) :
    fderiv ℝ f p (Normal.gamma4 M p i j) =
      fderiv ℝ (fderiv ℝ f) p i j +
        Normal.gamma4 N (f p) (fderiv ℝ f p i) (fderiv ℝ f p j) := by
  let L := fderiv ℝ f p
  let H := fderiv ℝ (fderiv ℝ f) p
  have hc := (hn.differentiableAt (by simp)).hasFDerivAt.comp p
    (hf.differentiableAt (by simp)).hasFDerivAt
  have hd := ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have deriv (a u v : Space) :
      fderiv ℝ M p a u v = N (f p) (L u) (H a v) +
        (N (f p) (H a u) (L v) + fderiv ℝ N (f p) (L a) (L u) (L v)) := by
    have left := ((hm.differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const u p)).clm_apply (hasFDerivAt_const v p)
    have right := (hc.clm_apply (hd.clm_apply (hasFDerivAt_const u p))).clm_apply
      (hd.clm_apply (hasFDerivAt_const v p))
    have eq := left.unique (right.congr_of_eventuallyEq (he.mono fun _ hx ↦ hx u v))
    simpa [L, H] using DFunLike.congr_fun eq a
  have swap (a b : Space) : H a b = H b a := hf.isSymmSndFDerivAt (by simp) a b
  apply hj.injective
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨k, rfl⟩ := hl w
  change N (f p) (L (gamma4 M p i j)) (L k) =
    N (f p) (H i j + gamma4 N (f p) (L i) (L j)) (L k)
  rw [← he.self_of_nhds, gamma4_lower hi, map_add, add_apply,
    gamma4_lower hj, lowered_apply, lowered_apply, deriv i, deriv j, deriv k]
  rw [swap j i, swap k i, swap k j, hs.self_of_nhds (L j) (H i k)]
  ring

end Hopf.Ambient.Cheeger.Parametric
