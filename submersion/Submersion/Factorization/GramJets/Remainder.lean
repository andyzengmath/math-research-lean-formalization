module

public import Submersion.Factorization.GramJets.Energy

/-!
# The exact factorial in the operator Taylor remainder

Apply the scalar Lagrange theorem to continuous linear tests. Testing
against the image of each vector gives the operator norm bound.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.GramJets

open Submersion.Interval Interval.Local Interval.Fractions
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : ℝ → V}
  {x r t B : ℝ} {d : ℕ}

theorem scaled_mem (p : 0 < r) (ht : t ∈ window 1) : r*t ∈ window r := by
  rw [window, mem_Icc, ← abs_le, abs_mul, abs_of_pos p]
  exact mul_le_of_le_one_right p.le (abs_le.mpr ht)

theorem offset (p : 0 < r) (ht : t ∈ window 1) {y : ℝ} (hy : y ∈ uIcc x (x+r*t)) :
    y-x ∈ window r := by
  obtain ⟨l, u⟩ := scaled_mem p ht
  have m : y ∈ Icc (x-r) (x+r) := uIcc_subset_Icc
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hy
  exact ⟨by linarith [m.1], by linarith [m.2]⟩

theorem lagrange (p : 0 < r) (s : SmoothWindow g x r) (ht : t ∈ window 1)
    (hd : 0 < d) (L : V →L[ℝ] ℝ) :
    ∃ y ∈ window r, L (g (x+r*t) - jetSum g x r d t) =
      L (iteratedDeriv d g (x+y)) * (r*t)^d / (d.factorial : ℝ) := by
  by_cases zero : t = 0
  · exact ⟨0, ⟨by linarith, p.le⟩, by simp [zero, jetSum_zero _ _ _ hd, zero_pow hd.ne']⟩
  have ne : x ≠ x+r*t := by simpa using (mul_ne_zero p.ne' zero).symm
  have sm (y) (hy : y ∈ uIcc x (x+r*t)) : ContDiffAt ℝ ∞ g y := by
    simpa using s _ (offset p ht hy)
  have f (y) (hy : y ∈ uIcc x (x+r*t)) : ContDiffAt ℝ ∞ (L ∘ g) y :=
    L.contDiff.contDiffAt.comp y (sm y hy)
  obtain _ | n := d
  · omega
  obtain ⟨y, hy, eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) ne
    (f := L ∘ g) (fun y h ↦ ((f y h).of_le (by simp)).contDiffWithinAt)
  have mem : y ∈ uIcc x (x+r*t) := Ioo_subset_Icc_self hy
  have val : taylorWithinEval (L ∘ g) n (uIcc x (x+r*t)) x (x+r*t) =
      L (jetSum g x r (n+1) t) := by
    rw [taylor_within_apply, jetSum, map_sum, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ne)
      ((f x left_mem_uIcc).of_le (by simp)) left_mem_uIcc, linear_jet L (s.center p), map_smul]
  refine ⟨y-x, offset p ht mem, ?_⟩
  rw [val, add_sub_cancel_left, linear_jet L (sm y mem)] at eq
  rw [map_sub, add_sub_cancel]
  exact eq

theorem test_error (p : 0 < r) (s : SmoothWindow g x r) (ht : t ∈ window 1)
    (hd : 0 < d) (L : V →L[ℝ] ℝ) (k : 0 ≤ B) (b : ∀ w, ‖L w‖ ≤ B * ‖w‖) :
    ‖L (g (x+r*t) - jetSum g x r d t)‖ ≤ B * (energy g x r d * |t|^d) := by
  obtain ⟨y, hy, eq⟩ := lagrange p s ht hd L
  obtain ⟨_, _, _, top⟩ := peak_last p s d
  have l := (b _).trans (mul_le_mul_of_nonneg_left (top y hy) k)
  rw [eq, norm_div, norm_mul, norm_pow, norm_mul, Real.norm_of_nonneg p.le,
    Real.norm_eq_abs t, Real.norm_natCast]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ (r*|t|)^d)) (Nat.cast_nonneg _)).trans ?_
  have le : r^d / (d.factorial : ℝ) * maximum g x r d ≤ energy g x r d :=
    le_add_of_nonneg_left (size_nonneg g x p d)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right le (pow_nonneg (abs_nonneg t) d)) k)
  exact le_of_eq (by rw [mul_pow]; ring)

theorem operator_error {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G : ℝ → H →L[ℝ] H} (p : 0 < r) (s : SmoothWindow G x r) (ht : t ∈ window 1)
    (hd : 0 < d) : ‖G (x+r*t) - jetSum G x r d t‖ ≤ energy G x r d * |t|^d := by
  have pos := (size_nonneg G x p d).trans (size_le p s d)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  let v := (G (x+r*t) - jetSum G x r d t) u
  let L : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ H u)
  have b (T) : ‖L T‖ ≤ (‖v‖ * ‖u‖) * ‖T‖ :=
    (norm_inner_le_norm v (T u)).trans
      ((mul_le_mul_of_nonneg_left (T.le_opNorm u) (norm_nonneg v)).trans_eq (by ring))
  have est := test_error p s ht hd L (by positivity) b
  change ‖⟪v, v⟫_ℝ‖ ≤ _ at est
  rw [real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)] at est
  change ‖v‖ ≤ _
  rcases (norm_nonneg v).eq_or_lt with eq | lt
  · rw [← eq]
    positivity
  apply (mul_le_mul_iff_of_pos_left lt).mp
  exact ((sq _).symm.trans_le est).trans_eq (by ring)

end Submersion.Factorization.GramJets
