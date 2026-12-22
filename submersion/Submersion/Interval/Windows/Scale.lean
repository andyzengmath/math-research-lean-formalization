module

public import Submersion.Interval.Rational.FiniteType
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A Lipschitz scale from the first N jets

Take the largest of the corresponding roots of the jet norms.
A downward induction with the mean value inequality gives the
Lipschitz constant one without differentiating any root.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Windows

open Assembly Factorization Local

def core : Set ℝ := Icc (-7/4) (7/4)

theorem core_sub : core ⊆ inputDomain :=
  Icc_subset_Ioo (by norm_num : (-2:ℝ) < -7/4) (by norm_num : (7:ℝ)/4 < 2)

theorem large_sub : large ⊆ core :=
  Ioo_subset_Icc_self.trans
    (Icc_subset_Icc (by norm_num : (-7:ℝ)/4 ≤ -3/2) (by norm_num : (3:ℝ)/2 ≤ 7/4))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : ℝ → V} {N : ℕ} {r : ℝ → ℝ}

structure Scale (X : ℝ → V) (N : ℕ) (r : ℝ → ℝ) : Prop where
  range : ∀ x ∈ core, r x ∈ Icc (0:ℝ) 1
  upper : ∀ x ∈ core, ∀ i < N, ‖iteratedDeriv i X x‖ ≤ r x ^ (N-i)
  attained : ∀ x ∈ core, ∃ i < N, ‖iteratedDeriv i X x‖ = r x ^ (N-i)
  lip : ∀ x ∈ core, ∀ y ∈ core, r y ≤ r x + dist x y

theorem point_scale (p : 0 < N) (x : ℝ) (unit : ∀ i ≤ N, ‖iteratedDeriv i X x‖ ≤ 1) :
    ∃ R ∈ Icc (0:ℝ) 1, (∀ i < N, ‖iteratedDeriv i X x‖ ≤ R ^ (N-i)) ∧
      ∃ i < N, ‖iteratedDeriv i X x‖ = R ^ (N-i) := by
  let R (i : ℕ) := ‖iteratedDeriv i X x‖ ^ (((N-i:ℕ) : ℝ)⁻¹)
  have eq (i) (hi : i < N) : R i ^ (N-i) = ‖iteratedDeriv i X x‖ :=
    Real.rpow_inv_natCast_pow (norm_nonneg _) (by omega)
  have nn (i) : 0 ≤ R i := Real.rpow_nonneg (norm_nonneg _) _
  obtain ⟨j, hj, best⟩ := Finset.exists_max_image (Finset.range N) R
    (Finset.nonempty_range_iff.mpr p.ne')
  have l := Finset.mem_range.mp hj
  refine ⟨R j, ⟨nn _, ?_⟩, ?_, j, l, (eq j l).symm⟩
  · apply (pow_le_pow_iff_left₀ (nn _) zero_le_one (show N-j ≠ 0 by omega)).mp
    rw [eq _ l, one_pow]
    exact unit j l.le
  · intro i hi
    rw [← eq i hi]
    exact pow_le_pow_left₀ (nn _) (best _ (Finset.mem_range.mpr hi)) _

theorem segment_estimate (smooth : ContDiffOn ℝ ∞ X inputDomain)
    (top : ∀ t ∈ core, ‖iteratedDeriv N X t‖ ≤ 1) {x y : ℝ} (hx : x ∈ core) (hy : y ∈ core)
    {R : ℝ} (p : 0 ≤ R) (initial : ∀ i < N, ‖iteratedDeriv i X x‖ ≤ R ^ (N-i)) :
    ∀ i ≤ N, ∀ t ∈ uIcc x y, ‖iteratedDeriv i X t‖ ≤ (R + dist x y) ^ (N-i) := by
  have sub : uIcc x y ⊆ core := ordConnected_Icc.uIcc_subset hx hy
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    intro t ht
    simpa using top t (sub ht)
  | of_succ i hi ih =>
    intro t ht
    have reg (z) (hz : z ∈ uIcc x y) : DifferentiableAt ℝ (iteratedDeriv i X) z :=
      ((smooth_jet isOpen_Ioo smooth i).contDiffAt
        (isOpen_Ioo.mem_nhds (core_sub (sub hz)))).differentiableAt (by simp)
    have b (z) (hz : z ∈ uIcc x y) :
        ‖deriv (iteratedDeriv i X) z‖ ≤ (R + dist x y) ^ (N-(i+1)) := by
      rw [← iteratedDeriv_succ]
      exact ih z hz
    have step := (convex_uIcc x y).norm_image_sub_le_of_norm_deriv_le
      reg b left_mem_uIcc ht
    have near : ‖t-x‖ ≤ dist x y := by
      rw [← dist_eq_norm, dist_comm]
      exact Real.dist_left_le_of_mem_uIcc ht
    refine (norm_le_norm_sub_add _ (iteratedDeriv i X x)).trans ?_
    have l := step.trans (mul_le_mul_of_nonneg_left near (by positivity))
    have val := initial i hi
    rw [show N-i = N-(i+1)+1 by omega, pow_succ] at val ⊢
    refine (add_le_add l val).trans ?_
    have power := pow_le_pow_left₀ p (le_add_of_nonneg_right (dist_nonneg (x := x) (y := y)))
      (N-(i+1))
    linarith only [mul_le_mul_of_nonneg_right power p]

theorem scale_exists (p : 0 < N) (smooth : ContDiffOn ℝ ∞ X inputDomain)
    (unit : JetBound norm X core N 1) : ∃ r, Scale X N r := by
  have localData (x) (hx : x ∈ core) := point_scale p x (unit.2 x hx)
  choose! r bounds major maxJet using localData
  refine ⟨r, bounds, major, maxJet, ?_⟩
  intro x hx y hy
  obtain ⟨i, hi, e⟩ := maxJet y hy
  have px := (bounds x hx).1
  apply (pow_le_pow_iff_left₀ (bounds y hy).1 (by positivity)
    (show N-i ≠ 0 by omega)).mp
  rw [← e]
  exact segment_estimate smooth (fun t ht ↦ unit.2 t ht N le_rfl)
    hx hy px (major x hx) i hi.le y right_mem_uIcc

theorem Scale.zero_iff (s : Scale X N r) {x} (hx : x ∈ core) :
    r x = 0 ↔ ∀ i < N, iteratedDeriv i X x = 0 := by
  constructor
  · intro h i hi
    have e := s.upper x hx i hi
    rw [h, zero_pow (by omega : N-i ≠ 0)] at e
    exact norm_le_zero_iff.mp e
  · intro h
    obtain ⟨i, hi, e⟩ := s.attained x hx
    rw [h i hi, norm_zero] at e
    exact eq_zero_of_pow_eq_zero e.symm

theorem Scale.flat (s : Scale X N r) {x} (hx : x ∈ core) (f : FlatAt X x) : r x = 0 :=
  (s.zero_iff hx).mpr fun i _ ↦ f i

end Submersion.Interval.Windows
