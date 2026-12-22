module

public import Submersion.Interval.Rational.Extraction
public import Submersion.Interval.Monic.Quadratic

/-!
# A bounded high-order quotient forces a small affine remainder

For x = t−z, passage from F to its first divided difference takes
(x²+b²)F = u+xv to the same equation with coefficients (v,−F(z)).
Each such step gains a power of b for the original complex value.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local.Rational

variable {V : Type} [NormedAddCommGroup V] {b z a B : ℝ} {n : ℕ}
  {u v : V} {F : ℝ → V}

structure Small (b : ℝ) (n : ℕ) (B : ℝ) (u v : V) : Prop where
  re : ‖u‖ ≤ B*b^n
  im : b*‖v‖ ≤ B*b^n

theorem Small.weaken {K : ℝ} (s : Small b n B u v) (p : 0 ≤ b) (le : B ≤ K) :
    Small b n K u v :=
  ⟨s.re.trans (mul_le_mul_of_nonneg_right le (pow_nonneg p _)),
    s.im.trans (mul_le_mul_of_nonneg_right le (pow_nonneg p _))⟩

theorem Small.both (s : Small b (n+1) B u v) (p : 0 < b) (le : b ≤ 1) (k : 0 ≤ B) :
    ‖u‖ ≤ B*b^n ∧ ‖v‖ ≤ B*b^n := by
  refine ⟨s.re.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p.le le
    (Nat.le_succ _)) k), ?_⟩
  apply (mul_le_mul_iff_of_pos_left p).mp
  rw [mul_left_comm, ← pow_succ']
  exact s.im

variable [NormedSpace ℝ V] [CompleteSpace V]

theorem affine_shift (ha : a ∈ Ioo (0:ℝ) (1/4)) (hz : z ∈ box a) (hb : b ∈ Ioo (0:ℝ) a)
    (bf : Bound (box (2*a)) (n+1) F B)
    (eq : ∀ t ∈ box (2*a), quad z b t • F t = u + (t-z) • v) :
    ∀ t ∈ box (2*a), quad z b t • divided z F t = v + (t-z) • (-F z) := by
  have center : z ∈ box (2*a) := box_mono (by linarith [ha.1]) hz
  have low : b^2 • F z = u := by simpa [quad] using eq z center
  have zle : ‖F z‖ ≤ B := by simpa using bf.jets.2 z center 0 (Nat.zero_le _)
  have vle : ‖v‖ ≤ ‖v‖ := le_rfl
  have left := (quad_bound ha hz hb n).smul (bf.divided_bound center)
  have right := (constant_bound n vle).add ((linear_bound ha hz n).smul
    (constant_bound n (show ‖-F z‖ ≤ B by rwa [norm_neg])))
  intro x hx
  apply from_puncture left right hx
  have avoid : ∀ᶠ t in 𝓝[≠] x, t ≠ z := by
    by_cases e : x = z
    · subst x
      exact self_mem_nhdsWithin
    · exact eventually_ne_nhdsWithin e
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioo.eventually_mem hx),
    avoid] with t ht ne
  apply (smul_right_inj (sub_ne_zero.mpr ne)).mp
  rw [smul_comm (t-z), ← sub_eq_smul bf.on center ht, smul_sub, eq t ht, ← low]
  unfold quad
  module

theorem small_of_divisible (ha : a ∈ Ioo (0:ℝ) (1/4)) (hz : z ∈ box a)
    (hb : b ∈ Ioo (0:ℝ) a) (bf : Bound (box (2*a)) (n+1) F B)
    (eq : ∀ t ∈ box (2*a), quad z b t • F t = u + (t-z) • v) : Small b n B u v := by
  have center : z ∈ box (2*a) := box_mono (by linarith [ha.1]) hz
  have le : b ≤ 1 := by linarith [hb.2, ha.2]
  have p := hb.1
  have h₀ {W : ℝ → V} {r s : V}
      (h : ∀ t ∈ box (2*a), quad z b t • W t = r + (t-z) • s) :
      ‖r‖ = b^2 * ‖W z‖ := by
    have val : b^2 • W z = r := by simpa [quad] using h z center
    rw [← val, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  induction n generalizing F u v with
  | zero =>
    have a₀ : ‖F z‖ ≤ B := by simpa using bf.jets.2 z center 0 (Nat.zero_le _)
    have a₁ : ‖divided z F z‖ ≤ B := by
      simpa using (bf.divided_bound center).jets.2 z center 0 (Nat.zero_le _)
    have e := affine_shift ha hz hb bf eq
    have k : b^2 ≤ 1 := pow_le_one₀ p.le le
    constructor
    · rw [h₀ eq, pow_zero, mul_one]
      exact (mul_le_of_le_one_left (norm_nonneg _) k).trans a₀
    · rw [h₀ e, pow_zero, mul_one]
      exact (mul_le_of_le_one_left (by positivity) le).trans
        ((mul_le_of_le_one_left (norm_nonneg _) k).trans a₁)
  | succ n ih =>
    have s := ih (bf.divided_bound center) (affine_shift ha hz hb bf eq)
    have t := s.im
    rw [norm_neg] at t
    constructor
    · rw [h₀ eq, sq, mul_assoc, pow_succ' b n, mul_left_comm B b]
      exact mul_le_mul_of_nonneg_left t p.le
    · rw [pow_succ' b n, mul_left_comm B b]
      exact mul_le_mul_of_nonneg_left s.re p.le

end Submersion.Interval.Local.Rational
