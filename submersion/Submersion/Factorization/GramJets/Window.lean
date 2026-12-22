module

public import Submersion.Factorization.GramJets.UnitWindow
public import Submersion.Factorization.Rapid

/-!
# Returning from unit coordinates to the original window

The factor may be chosen independently for each center. A common
constant works for all derivative orders through m, and is chosen
before the input, radius and rank.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.GramJets

open Submersion.Interval Interval.Local Interval.Fractions Interval.Local.Rational

variable {p n m k : ℕ} {G : ℝ → Op p} {ε x r : ℝ}

def rescale (x r : ℝ) (Q : ℝ → Mat p n) (y : ℝ) := Q (r⁻¹ * (y-x))

theorem rescale_jet {Q : ℝ → Mat p n} (s : ContDiffAt ℝ ∞ Q 0) (x r : ℝ) (j : ℕ) :
    iteratedDeriv j (rescale x r Q) x = (r^j)⁻¹ • iteratedDeriv j Q 0 := by
  have h : ContDiffAt ℝ ∞ Q (r⁻¹ * (0:ℝ)) := by simpa
  unfold rescale
  simp only [iteratedDeriv_comp_sub_const j (fun t ↦ Q (r⁻¹ * t)) x, sub_self]
  rw [zoom_jet r⁻¹ h, mul_zero, inv_pow]

theorem rescale_lift (pr : 0 < r) {Q : ℝ → Mat p n}
    (l : ∀ t ∈ window 1, LiftAt (scaled G x r) Q t) (y : ℝ) (hy : y ∈ Ioo (x-r) (x+r)) :
    ContDiffAt ℝ ∞ (rescale x r Q) y ∧ gram (rescale x r Q y) = entries (G y) := by
  have u : r⁻¹ * (y-x) ∈ window 1 := by
    rw [window, mem_Icc, ← abs_le, abs_mul, abs_of_pos (inv_pos.mpr pr),
      inv_mul_le_iff₀ pr, mul_one, abs_le]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h := l _ u
  refine ⟨h.1.comp (f := fun z ↦ r⁻¹ * (z-x)) y (by fun_prop), ?_⟩
  rw [rescale, h.2, scaled, mul_inv_cancel_left₀ pr.ne', add_sub_cancel]

structure WindowLift (G : ℝ → Op p) (x r : ℝ) (m : ℕ) (K : ℝ)
    (C : ℝ → Mat p (2*p)) : Prop where
  smooth : ContDiffOn ℝ ∞ C (Ioo (x-r) (x+r))
  factor : ∀ y ∈ Ioo (x-r) (x+r), gram (C y) = entries (G y)
  jets : ∀ j ≤ m, frobenius (iteratedDeriv j C x) ≤ K * (r^j)⁻¹ * √(energy G x r (2*m))

theorem window_lift (p m : ℕ) (pm : 0 < m) :
    ∃ K : ℝ, 0 < K ∧ ∀ (G : ℝ → Op p) (x r : ℝ) (k : ℕ), 0 < r → 0 < k →
      RankWindow G k x r → ∃ C, WindowLift G x r m K C := by
  obtain ⟨A, a, get⟩ := unit_window p m pm
  let L := √((p:ℝ)*((2*p:ℕ):ℝ))
  have pl : 0 ≤ L := Real.sqrt_nonneg _
  refine ⟨L*A+1, by positivity, ?_⟩
  intro G x r k pr pk s
  obtain ⟨Q, l, h⟩ := get G x r k pr pk s
  refine ⟨rescale x r Q, fun y hy ↦ (rescale_lift pr l y hy).1.contDiffWithinAt,
    fun y hy ↦ (rescale_lift pr l y hy).2, ?_⟩
  intro j hj
  let E := energy G x r (2*m)
  have le : ‖iteratedDeriv j (rescale x r Q) x‖ ≤ (r^j)⁻¹ * (A * √E) := by
    rw [rescale_jet (l 0 (by simp [window])).1, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (h j hj) (by positivity)
  apply (Assembly.frobenius_bound (by positivity) le).trans
  change L * ((r^j)⁻¹ * (A * √E)) ≤ (L*A+1) * (r^j)⁻¹ * √E
  linarith only [show 0 ≤ (r^j)⁻¹ * √E by positivity]

def radiusAt (x : ℝ) := |x|/4

structure Curve (ε : ℝ) (k : ℕ) (G : ℝ → Op p) : Prop where
  radius : 0 < ε
  positive : 0 < k
  smooth : ContDiffOn ℝ ∞ G (box ε)
  flat : FlatAt G 0
  psd : ∀ t ∈ box ε, PSD (entries (G t))
  constant_rank : ∀ t ∈ box ε, t ≠ 0 → rank (entries (G t)) = k

theorem Curve.window (h : Curve ε k G) (hx : 0 < |x|) (l : |x| < ε/2) :
    RankWindow G k x (radiusAt x) := by
  intro t ht
  have a : |t| ≤ |x|/4 := abs_le.mpr ht
  have b : x+t ∈ box ε := abs_lt.mp ((abs_add_le x t).trans_lt (by linarith))
  have c : x+t ≠ 0 := by
    intro eq
    rw [show t = -x by linarith, abs_neg] at a
    linarith
  filter_upwards [isOpen_Ioo.eventually_mem b, eventually_ne_nhds c] with y hy ne
  exact ⟨h.smooth.contDiffAt (isOpen_Ioo.mem_nhds hy), h.psd y hy, h.constant_rank y hy ne⟩

end Submersion.Factorization.GramJets
