module

public import Submersion.Interval.Windows.Charts

/-!
# Uniform finite-type data in the positive-scale charts

A radius of one eighth of the jet scale keeps the whole normalized
unit interval in the region of control, even near the artificial ends.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Windows

open Assembly Local

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {d n s N : ℕ} {X : ℝ → Rows H d} {r : ℝ → ℝ} {x : ℝ}

theorem norm_bound (u : JetBound hsNorm X core s 1) (le : N ≤ s) :
    JetBound norm X core N 1 :=
  ⟨zero_le_one, fun t ht i hi ↦ (norm_le_hs _).trans (u.2 t ht i (hi.trans le))⟩

theorem window (h : Scale X N r) (hx : x ∈ large) {t} (ht : t ∈ box 1) :
    x + (r x/8)*t ∈ core ∧ r (x + (r x/8)*t) ≤ 2*r x := by
  have c := large_sub hx
  have z := h.range x c
  have v : |r x/8*t| ≤ r x/8 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg z.1 (by norm_num))]
    exact mul_le_of_le_one_right (div_nonneg z.1 (by norm_num)) (abs_lt.mpr ht).le
  have y : x + (r x/8)*t ∈ core := by
    change -3/2 < x ∧ x < 3/2 at hx
    constructor <;> linarith [(abs_le.mp v).1, (abs_le.mp v).2, z.2]
  refine ⟨y, (h.lip x c _ y).trans ?_⟩
  rw [dist_comm, Real.dist_eq, add_sub_cancel_left]
  linarith [abs_nonneg (r x/8*t)]

theorem scaled_norm (h : Scale X N r) (unit : JetBound hsNorm X core s 1)
    (hx : x ∈ large) {t} (ht : t ∈ box 1) (i) (hi : i ≤ s) :
    (r x/8)^i * ‖iteratedDeriv i X (x+(r x/8)*t)‖ ≤ 2^N * r x^N := by
  obtain ⟨hy, l⟩ := window h hx ht
  obtain ⟨p, u⟩ := h.range x (large_sub hx)
  rcases lt_or_ge i N with lo | ge
  · have g := (h.upper _ hy _ lo).trans (pow_le_pow_left₀ (h.range _ hy).1 l _)
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : r x/8 ≤ 2*r x) i)
      g (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← pow_add, Nat.add_sub_of_le lo.le, mul_pow]
  · have g := (norm_le_hs _).trans (unit.2 _ hy i hi)
    refine (mul_le_of_le_one_right (by positivity) g).trans ?_
    rw [← mul_pow]
    exact (pow_le_pow_of_le_one (by positivity : 0 ≤ r x/8) (by linarith) ge).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) N)

def cap (d N : ℕ) : ℝ := 1 + √(d:ℝ)*2^N

theorem cap_pos (d N : ℕ) : 0 < cap d N := by unfold cap; positivity

def mass (d N : ℕ) (R : ℝ) := cap d N * R^N

theorem mass_pos (d N : ℕ) {R : ℝ} (p : 0 < R) : 0 < mass d N R :=
  mul_pos (cap_pos _ _) (pow_pos p _)

theorem scaled_hs {A R : ℝ} (p : 0 < R) (c : 0 < A)
    (sm : ContDiffOn ℝ ∞ X inputDomain) {t} (ht : x + R*t ∈ inputDomain) (i : ℕ) :
    hsNorm (iteratedDeriv i (zoom x R A X) t) =
      A⁻¹ * (R^i * hsNorm (iteratedDeriv i X (x + R*t))) := by
  rw [zoom_jet isOpen_Ioo sm A i ht, hs_scale, hs_scale,
    Real.norm_of_nonneg (inv_pos.mpr c).le, Real.norm_of_nonneg (pow_nonneg p.le _)]

theorem normalized (h : Scale X N r) (hx : x ∈ large) (p : 0 < r x)
    (sm : ContDiffOn ℝ ∞ X inputDomain) (unit : JetBound hsNorm X core s 1) :
    JetBound hsNorm (zoom x (r x/8) (mass d N (r x)) X) (box 1) s 1 := by
  refine ⟨zero_le_one, ?_⟩
  intro t ht i hi
  rw [scaled_hs (by positivity) (mass_pos _ _ p) sm (core_sub (window h hx ht).1),
    inv_mul_le_iff₀ (mass_pos _ _ p), mul_one]
  have le := scaled_norm h unit hx ht i hi
  refine (mul_le_mul_of_nonneg_left (hs_bound (norm_nonneg _) le_rfl) (by positivity)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left le (Real.sqrt_nonneg _)).trans ?_
  rw [← mul_assoc, mass]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem detected (h : Scale X N r) (hx : x ∈ large) (p : 0 < r x)
    (sm : ContDiffOn ℝ ∞ X inputDomain) :
    ∃ i ≤ N, (8^N * cap d N)⁻¹ ≤
      hsNorm (iteratedDeriv i (zoom x (r x/8) (mass d N (r x)) X) 0) := by
  obtain ⟨i, hi, e⟩ := h.attained x (large_sub hx)
  refine ⟨i, hi.le, ?_⟩
  have center : x + r x/8*0 ∈ inputDomain := by simpa using core_sub (large_sub hx)
  rw [scaled_hs (by positivity) (mass_pos _ _ p) sm center, mul_zero, add_zero]
  have c := cap_pos d N
  have pa := mass_pos d N p
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_le_hs _) (by positivity)) (inv_pos.mpr pa).le)
  rw [e, pow_sub₀ (r x) p.ne' hi.le, mass, div_pow]
  have pow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) hi.le
  field_simp
  exact pow

end Submersion.Interval.Windows
