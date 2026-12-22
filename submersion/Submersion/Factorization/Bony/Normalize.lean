module

public import Submersion.Factorization.Bony.Local
public import Submersion.Interval.Windows.Atlas

/-!
# Scalar normalization and return to physical coordinates

The normalization uses the Lipschitz jet scale from the interval
theorem. The same mass determines the size of the two-square lift
and the threshold for a change of direction.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Bony

open Submersion.Interval Interval.Assembly Interval.Local Interval.Windows

variable {s N M n : ℕ} {f ρ : ℝ → ℝ} {x δ R K : ℝ}

theorem scalar_window (h : Scale f N ρ) (hx : x ∈ large) {t} (ht : t ∈ box 1) :
    x + (ρ x/8)*t ∈ core ∧ ρ (x + (ρ x/8)*t) ≤ 2*ρ x := by
  have c := large_sub hx
  have z := h.range x c
  have v : |ρ x/8*t| ≤ ρ x/8 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg z.1 (by norm_num))]
    exact mul_le_of_le_one_right (div_nonneg z.1 (by norm_num)) (abs_lt.mpr ht).le
  have y : x + (ρ x/8)*t ∈ core := by
    change -3/2 < x ∧ x < 3/2 at hx
    constructor <;> linarith [(abs_le.mp v).1, (abs_le.mp v).2, z.2]
  refine ⟨y, (h.lip x c _ y).trans ?_⟩
  rw [dist_comm, Real.dist_eq, add_sub_cancel_left]
  linarith [abs_nonneg (ρ x/8*t)]

def normalized (N : ℕ) (x R : ℝ) (f : ℝ → ℝ) :=
  zoom x (R/8) (mass 1 N R) f

theorem normalized_bound (h : Scale f N ρ) (hx : x ∈ large) (p : 0 < ρ x)
    (sm : ContDiff ℝ ∞ f) (unit : JetBound norm f core s 1) :
    Bound (box 1) s (normalized N x (ρ x) f) 1 := by
  have a := mass_pos 1 N p
  have l := (h.range x (large_sub hx)).2
  have reg : ContDiff ℝ ∞ (normalized N x (ρ x) f) := by unfold normalized zoom; fun_prop
  refine ⟨fun _ _ ↦ reg.contDiffAt, zero_le_one, ?_⟩
  intro t ht i hi
  obtain ⟨hy, capR⟩ := scalar_window h hx ht
  rw [normalized, Windows.zoom_jet isOpen_univ sm.contDiffOn _ _ (mem_univ _),
    norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr a).le,
    Real.norm_of_nonneg (by positivity : 0 ≤ (ρ x/8)^i), inv_mul_le_iff₀ a, mul_one]
  have high : 2^N * ρ x^N ≤ mass 1 N (ρ x) := by
    unfold mass cap
    simp only [Nat.cast_one, Real.sqrt_one, one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  refine le_trans ?_ high
  rw [← mul_pow]
  rcases lt_or_ge i N with lo | ge
  · have g := (h.upper _ hy _ lo).trans (pow_le_pow_left₀ (h.range _ hy).1 capR _)
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : ρ x/8 ≤ 2*ρ x) i)
      g (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← pow_add, Nat.add_sub_of_le lo.le]
  · refine (mul_le_of_le_one_right (by positivity) (unit.2 _ hy i hi)).trans ?_
    exact (pow_le_pow_of_le_one (by positivity : 0 ≤ ρ x/8) (by linarith) ge).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) N)

theorem normalized_detect (h : Scale f N ρ) (hx : x ∈ large) (p : 0 < ρ x)
    (sm : ContDiff ℝ ∞ f) :
    ∃ i ≤ N, (8^N * cap 1 N)⁻¹ ≤ ‖iteratedDeriv i (normalized N x (ρ x) f) 0‖ := by
  obtain ⟨i, hi, e⟩ := h.attained x (large_sub hx)
  have a := mass_pos 1 N p
  have c := cap_pos 1 N
  refine ⟨i, hi.le, ?_⟩
  rw [normalized, Windows.zoom_jet isOpen_univ sm.contDiffOn _ _ (mem_univ _),
    norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr a).le,
    Real.norm_of_nonneg (by positivity : 0 ≤ (ρ x/8)^i), mul_zero, add_zero, e,
    pow_sub₀ (ρ x) p.ne' hi.le, mass, div_pow]
  have pw := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) hi.le
  field_simp
  exact pw

structure LiftAt (f : ℝ → ℝ) (n M : ℕ) (K R : ℝ) (F : ℝ → ℂ) (x : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ F x
  square : ‖F x‖^2 = f x
  jets : Control n M K R F x

theorem restore_lift_jet {A t : ℝ} {F : ℝ → ℂ} (b : Bound (box δ) n F K)
    (p : 0 < R) (a : 0 < A) (ht : (t-x)/R ∈ box δ) (i) (hi : i ≤ n) :
    ‖iteratedDeriv i (restore x R A F) t‖ ≤ √A * (R⁻¹)^i * K := by
  let g (t : ℝ) := (t-x)/R
  have dg (t) : HasDerivAt g R⁻¹ t := by
    simpa only [one_div] using (((hasDerivAt_id' t).sub_const x).div_const R)
  have reg : ContDiffAt ℝ i (F ∘ g) t :=
    ((b.smooth _ ht).of_le (by simp)).comp t (by unfold g; fun_prop)
  change ‖iteratedDeriv i (√A • (F ∘ g)) t‖ ≤ _
  rw [iteratedDeriv_const_smul reg, affine_jet isOpen_Ioo b.on g _ dg i ht,
    norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹ ^ i), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (b.jets.2 _ ht _ hi) (by positivity)

def chartCost (M : ℕ) (K δ : ℝ) := (√(cap 1 (M*2))*8^M*K)*(256/δ)^M

theorem return_chart (p : 0 < R) (d : δ ∈ Ioo (0:ℝ) 1) (k : 0 ≤ K) (le : n ≤ M)
    (h : Chart (normalized (M*2) x R f) n δ K) :
    ∃ F : ℝ → ℂ, ∀ y, dist y x < 16*(δ/256*R) →
      LiftAt f n M (chartCost M K δ) (δ/256*R) F y := by
  obtain ⟨F, b, eq⟩ := h
  have dp := d.1
  have a := mass_pos 1 (M*2) p
  have r : 0 < R/8 := by positivity
  refine ⟨restore x (R/8) (mass 1 (M*2) R) F, ?_⟩
  intro y hy
  have ht : (y-x)/(R/8) ∈ box δ := by
    apply abs_lt.mp
    rw [abs_div, abs_of_pos r, div_lt_iff₀ r, ← Real.dist_eq]
    nlinarith
  refine ⟨((b.smooth _ ht).comp y (f := fun t ↦ (t-x)/(R/8))
    (by fun_prop)).const_smul _, ?_, ?_⟩
  · rw [restore, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt a.le,
      eq _ ht, normalized, zoom, mul_div_cancel₀ _ r.ne', add_sub_cancel,
      smul_eq_mul, mul_inv_cancel_left₀ a.ne']
  · have z : Control n M (√(cap 1 (M*2))*8^M*K) R
        (restore x (R/8) (mass 1 (M*2) R) F) y :=
      fun i hi ↦ (restore_lift_jet b r a ht _ hi).trans (physical_jet p k 1 M (hi.trans le))
    have mult : 1 ≤ 256/δ := (le_div_iff₀ dp).mpr (by linarith [d.2])
    exact z.adjust (by positivity) p.le (by positivity) mult (le_of_eq (by field_simp))

end Submersion.Factorization.Bony
