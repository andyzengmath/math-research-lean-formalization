module

public import Submersion.Interval.Local.Bounds

/-!
# Uniform estimates under inversion and change of scale

Only the lower bound on a single scalar entry is used for inversion.
The change of scale holds locally, regardless of the extension outside
the source interval.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V}
  {I J : Set ℝ} {n : ℕ} {A B : ℝ}

def invCost (A c : ℝ) : ℕ → ℝ
  | 0 => c⁻¹
  | n+1 => max c⁻¹ (2^n * (2^n * invCost A c n * invCost A c n) * A)

theorem invCost_nonneg (A : ℝ) {c : ℝ} (p : 0 < c) (n : ℕ) : 0 ≤ invCost A c n := by
  cases n with
  | zero => exact inv_nonneg.mpr p.le
  | succ n => exact (inv_nonneg.mpr p.le).trans (le_max_left _ _)

theorem Bound.inv {g : ℝ → ℝ} (b : Bound I n g A) {c : ℝ} (p : 0 < c)
    (floor : ∀ x ∈ I, c ≤ ‖g x‖) :
    Bound I n (fun t ↦ (g t)⁻¹) (invCost A c n) := by
  have ne (x) (hx : x ∈ I) := norm_pos_iff.mp (p.trans_le (floor x hx))
  have val (x) (hx : x ∈ I) : ‖(g x)⁻¹‖ ≤ c⁻¹ := by
    rw [norm_inv]
    exact (inv_le_inv₀ (p.trans_le (floor x hx)) p).mpr (floor x hx)
  induction n with
  | zero =>
    refine ⟨fun _ h ↦ (b.smooth _ h).inv (ne _ h), invCost_nonneg _ p 0, ?_⟩
    intro x hx j hj
    simpa [show j = 0 by omega, invCost] using val x hx
  | succ n ih =>
    have u := ih (b.lower (Nat.le_succ _))
    have prod := (u.smul u).smul b.deriv_bound
    refine ⟨u.smooth, invCost_nonneg _ p _, ?_⟩
    rintro x hx (_ | j) hj
    · rw [iteratedDeriv_zero, invCost]
      exact le_max_of_le_left (val x hx)
    have eq : deriv (fun t ↦ (g t)⁻¹) =ᶠ[𝓝 x]
        fun t ↦ -(((g t)⁻¹ • (g t)⁻¹) • deriv g t) := by
      have diff : ContDiffAt ℝ 1 g x := (b.smooth x hx).of_le (by simp)
      filter_upwards [diff.eventually (by simp), diff.continuousAt.eventually_ne (ne x hx)]
        with y hy ny
      rw [((hy.differentiableAt one_ne_zero).hasDerivAt.fun_inv ny).deriv]
      simp only [smul_eq_mul, div_eq_mul_inv, sq]
      ring
    rw [iteratedDeriv_succ', eq.iteratedDeriv_eq, iteratedDeriv_fun_neg, norm_neg, invCost]
    exact le_max_of_le_right (prod.jets.2 x hx j (by omega))

theorem zoom_jet (a : ℝ) {x : ℝ} (s : ContDiffAt ℝ ∞ f (a*x)) (j : ℕ) :
    iteratedDeriv j (fun t ↦ f (a*t)) x = a^j • iteratedDeriv j f (a*x) := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    have one : ContDiffAt ℝ 1 f (a*x) := s.of_le (by simp)
    have eq : deriv (fun t ↦ f (a*t)) =ᶠ[𝓝 x] fun t ↦ a • deriv f (a*t) := by
      have cont : ContinuousAt (fun t : ℝ ↦ a*t) x := by fun_prop
      filter_upwards [cont.eventually (one.eventually (by simp))] with y hy
      have diff := (hy.differentiableAt one_ne_zero).hasDerivAt
      simpa only [Function.comp_def, mul_one] using
        (diff.scomp y ((hasDerivAt_id' y).const_mul a)).deriv
    rw [iteratedDeriv_succ', eq.iteratedDeriv_eq, iteratedDeriv_fun_const_smul_field,
      ih (s.derivWithin (by simp)), iteratedDeriv_succ', smul_smul, pow_succ']

theorem Bound.zoom (b : Bound I n f B) (a : ℝ) (maps : ∀ x ∈ J, a*x ∈ I) :
    Bound J n (fun t ↦ f (a*t)) (max ‖a‖ 1 ^ n * B) := by
  have q := b.jets.1
  refine ⟨fun x hx ↦ (b.smooth _ (maps x hx)).comp x
    (contDiffAt_const.mul contDiffAt_id), by positivity, ?_⟩
  intro x hx j hj
  rw [zoom_jet a (b.smooth _ (maps x hx)), norm_smul, norm_pow]
  apply mul_le_mul _ (b.jets.2 _ (maps x hx) j hj) (norm_nonneg _) (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _).trans
    (pow_le_pow_right₀ (le_max_right _ _) hj)

end Submersion.Interval.Local
