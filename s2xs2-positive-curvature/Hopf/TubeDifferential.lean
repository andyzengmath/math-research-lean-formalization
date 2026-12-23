import Hopf.TubeBasic

/-!
# Partial derivatives and positive normal Hessians
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Tube

variable {P V Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def verticalD (f : P × V → Y) (q : P × V) : V →L[ℝ] Y :=
  fderiv ℝ (fun w ↦ f (q.1, w)) q.2

theorem smooth_verticalD {f : P × V → Y} {q : P × V} (hf : ContDiffAt ℝ ∞ f q) :
    ContDiffAt ℝ ∞ (verticalD f) q := by
  let H := fun p : P × V ↦ fun w : V ↦ f (p.1, w)
  have h : ContDiffAt ℝ ∞ (Function.uncurry H) (q, q.2) :=
    hf.comp (q, q.2) (contDiffAt_fst.fst'.prodMk contDiffAt_snd)
  exact h.fderiv contDiffAt_snd (by simp)

theorem verticalD_eq {f : P × V → Y} {q : P × V} (hf : DifferentiableAt ℝ f q) :
    verticalD f q = fderiv ℝ f q ∘L ContinuousLinearMap.inr ℝ P V :=
  (hf.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)).fderiv

theorem smooth_gradient {f : P × V → ℝ} {q : P × V} (hf : ContDiffAt ℝ ∞ f q) :
    ContDiffAt ℝ ∞ (gradient f) q :=
  smooth_verticalD hf

theorem smooth_fiberHessian {f : P × V → ℝ} {q : P × V} (hf : ContDiffAt ℝ ∞ f q) :
    ContDiffAt ℝ ∞ (fiberHessian f) q :=
  smooth_verticalD (smooth_gradient hf)

theorem fiber_smooth {f : P × V → Y} {q : P × V} (hf : ContDiffAt ℝ ∞ f q) :
    ContDiffAt ℝ ∞ (fun w ↦ f (q.1,w)) q.2 :=
  hf.comp q.2 (contDiffAt_const.prodMk contDiffAt_id)

theorem positive_invertible [FiniteDimensional ℝ V] (A : Form V)
    (h : ∀ v : V, v ≠ 0 → 0 < A v v) : A.IsInvertible := by
  have hi : Function.Injective A := by
    intro u v he
    by_contra ne
    have hp := h (u - v) (sub_ne_zero.mpr ne)
    rw [map_sub A, he, sub_self] at hp
    exact lt_irrefl _ hp
  have hd : Module.finrank ℝ V = Module.finrank ℝ (Dual V) :=
    Subspace.dual_finrank_eq.symm.trans LinearMap.toContinuousLinearMap.finrank_eq
  let e := LinearEquiv.ofInjectiveOfFinrankEq A.toLinearMap hi hd
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

theorem PosHess.invertible [FiniteDimensional ℝ V] {f : V → ℝ} {w : V} (h : PosHess f w) :
    (hess f w).IsInvertible :=
  positive_invertible _ h

theorem StrongBall.positive {r b : ℝ} {f : V → ℝ} (h : StrongBall r b f) (hb : 0 < b)
    {w : V} (hw : ‖w‖ < r) : PosHess f w := by
  intro v hv
  exact (mul_pos (by positivity) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))).trans_le
    ((h w hw).2 v)

theorem StrongBall.shrink {r b s c : ℝ} {f : V → ℝ} (h : StrongBall r b f)
    (hs : s ≤ r) (hc : c ≤ b) : StrongBall s c f := by
  intro w hw
  obtain ⟨hd,hb⟩ := h w (hw.trans_le hs)
  refine ⟨hd,fun v ↦ le_trans ?_ (hb v)⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by norm_num)) (sq_nonneg _)

end Hopf.Tube
