module

public import Submersion.Factorization.Positive.Budget

/-!
# Differentiating the scalar invariants of the fourth jet

The derivative of the squared area uses no division by the transverse speed.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Positive

open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : Set ℝ} {G : ℝ → H →L[ℝ] H} {w : ℝ → H} {L : ℝ → ℝ} {x : ℝ}

namespace Root

theorem derivatives (a : Root U G w) (hx : x ∈ U) :
    HasDerivAt w (deriv w x) x ∧
    HasDerivAt (deriv w) (deriv (deriv w) x) x ∧
    HasDerivAt (deriv (deriv w)) (deriv (deriv (deriv w)) x) x ∧
    HasDerivAt (deriv (deriv (deriv w))) (deriv (deriv (deriv (deriv w))) x) x := by
  have h {v : ℝ → H} (s : ContDiffOn ℝ ∞ v U) : HasDerivAt v (deriv v x) x :=
    ((s.contDiffAt (a.op.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have s₁ : ContDiffOn ℝ ∞ (deriv w) U := a.smooth.deriv_of_isOpen a.op (by simp)
  have s₂ : ContDiffOn ℝ ∞ (deriv (deriv w)) U := s₁.deriv_of_isOpen a.op (by simp)
  exact ⟨h a.smooth, h s₁, h s₂, h (s₂.deriv_of_isOpen a.op (by simp))⟩

theorem invariants (a : Root U G w) (hx : x ∈ U) :
    HasDerivAt (fun t ↦ (jet w t).f) (2*(jet w x).z) x ∧
    HasDerivAt (fun t ↦ (jet w t).z) (jet w x).A x ∧
    HasDerivAt (fun t ↦ (jet w t).A) (3*(jet w x).B) x ∧
    HasDerivAt (fun t ↦ (jet w t).B) (jet w x).C x := by
  obtain ⟨d, e, k, l⟩ := a.derivatives hx
  refine ⟨(d.inner ℝ d).congr_deriv ?_, (d.inner ℝ e).congr_deriv ?_,
    ((e.inner ℝ e).fun_add (d.inner ℝ k)).congr_deriv ?_,
    ((e.inner ℝ k).fun_add ((d.inner ℝ l).div_const 3)).congr_deriv ?_⟩
  · rw [real_inner_comm (w x) (deriv w x)]
    exact (two_mul (jet w x).z).symm
  · exact add_comm _ _
  · simp only [Jet.B, jet, real_inner_comm (deriv (deriv w) x) (deriv w x)]
    ring
  · simp only [Jet.C, jet]
    ring

theorem length (a : Root U G w) (hx : x ∈ U) :
    HasDerivAt (fun t ↦ (jet w t).s) (jet w x).v x := by
  have p : 0 < (jet w x).s := norm_pos_iff.mpr (a.nz _ hx)
  have nz : (jet w x).f ≠ 0 := by rw [Jet.f_eq]; positivity
  have eq (t) : √((jet w t).f) = (jet w t).s := by
    rw [Jet.f_eq, Jet.s, Real.sqrt_sq (norm_nonneg _)]
  have d := (a.invariants hx).1.sqrt nz
  simp only [eq, (jet w x).z_eq] at d
  exact d.congr_deriv (by field_simp)

theorem area (a : Root U G w) (hx : x ∈ U) :
    HasDerivAt (fun t ↦ (jet w t).area) (jet w x).areaRate x := by
  obtain ⟨df, dz, _⟩ := a.invariants hx
  have e := (a.derivatives hx).2.1
  refine ((df.fun_mul (e.inner ℝ e)).fun_sub (dz.fun_pow 2)).congr_deriv ?_
  simp only [Jet.areaRate, Jet.A, jet, Nat.cast_ofNat, Nat.reduceSub,
    real_inner_comm (deriv (deriv w) x) (deriv w x)]
  ring

theorem denom (a : Root U G w) (hx : x ∈ U) (s : ContDiff ℝ ∞ L) :
    HasDerivAt (fun t ↦ (jet w t).D (L t)) ((jet w x).Ddot (L x) (deriv L x)) x := by
  have d := (s.differentiable (by simp) x).hasDerivAt
  refine ((a.invariants hx).2.2.1.fun_add
    ((d.const_mul 4).fun_mul (a.length hx))).congr_deriv ?_
  unfold Jet.Ddot
  ring

end Root

theorem corrected_deriv {f z A B D : ℝ → ℝ} {c r : ℝ}
    (df : HasDerivAt f (2*z x) x) (dz : HasDerivAt z (A x) x)
    (da : HasDerivAt A (3*B x) x) (db : HasDerivAt B c x)
    (dd : HasDerivAt D r x) (dl : HasDerivAt L (deriv L x) x) (nz : D x ≠ 0) :
    HasDerivAt (fun t ↦ corrected (f t) (z t) (A t) (B t) (D t) (L t))
      (correctedRate (f x) (z x) (A x) (B x) c (D x) r (L x) (deriv L x)) x := by
  have base := ((df.fun_mul da).fun_sub (dz.fun_pow 2)).fun_sub
    ((db.fun_mul (dz.fun_pow 3)).fun_div (dd.fun_pow 2) (pow_ne_zero 2 nz))
  have extra := (((dl.fun_pow 2).const_mul 100).fun_mul (df.fun_pow 2)).fun_div dd nz
  refine (base.fun_add extra).congr_deriv ?_
  simp only [correctedRate, Nat.cast_ofNat, Nat.reduceSub]
  field_simp
  ring

theorem adjust_deriv {q m : ℝ → ℝ} {p d : ℝ}
    (dq : HasDerivAt q p x) (dm : HasDerivAt m d x) (nz : q x^2 + m x ≠ 0) :
    HasDerivAt (fun t ↦ adjust (q t) (m t)) (adjustRate (q x) (m x) p d) x := by
  have h := dq.fun_pow 2
  refine (dq.fun_mul ((h.fun_sub dm).fun_div (h.fun_add dm) nz)).congr_deriv ?_
  simp only [adjustRate, Nat.cast_ofNat, Nat.reduceSub]
  field_simp
  ring

end Submersion.Factorization.Positive
