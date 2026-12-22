module

public import Submersion.Factorization.Bony.Composition
public import Submersion.Factorization.Bony.Polynomial
public import Submersion.Interval.Preparation.Sequence

/-!
# Uniform finite-type pairs

Preparation is used on a sequence with increasing derivative
bounds. The sign of the monic factor at the right of all its
roots fixes the sign of the smooth unit.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Bony

open Submersion.Interval Interval.Local

variable {k n : ℕ} {a B : ℝ} {g h u v : ℝ → ℝ}

theorem signs (ha : a ∈ Ioo (0:ℝ) (1/4)) (q : Prepared g a k n B h u v)
    (nn : ∀ t ∈ box 1, 0 ≤ g t) :
    (∀ t ∈ box a, 0 ≤ h t) ∧ MapsTo v (box a) (Icc (B+1)⁻¹ B) := by
  have b := q.unit.jets.1
  have sub : box a ⊆ box (4*a) := box_mono (by linarith [ha.1])
  have sub' : box (4*a) ⊆ box 1 := box_mono (by linarith [ha.2])
  have right : 2*a ∈ box (4*a) := by constructor <;> linarith [ha.1]
  have pr := right_positive q.split ha.1
  rw [q.toMonic _ right] at pr
  have positive (t) (ht : t ∈ box a) : 0 < u t := by
    by_contra! le
    have p := pos_of_mul_pos_left pr (nn _ (sub' right))
    obtain ⟨y, hy, e⟩ := isPreconnected_Ioo.intermediate_value (sub ht) right
      q.unit.on.continuousOn (show (0:ℝ) ∈ Icc (u t) (u (2*a)) from ⟨le, p.le⟩)
    have eq := q.cancel y hy
    simp [e] at eq
  constructor
  · intro t ht
    rw [q.toMonic t (sub ht)]
    exact mul_nonneg (positive t ht).le (nn _ (sub' (sub ht)))
  intro t ht
  have vu := q.cancel t (sub ht)
  have pv := pos_of_mul_pos_left (show 0 < v t * u t from vu.symm ▸ one_pos)
    (positive t ht).le
  have ub : u t ≤ B := by
    simpa [Real.norm_of_nonneg (positive t ht).le] using q.unit.jets.2 t (sub ht) 0 (by omega)
  constructor
  · rw [inv_le_iff_one_le_mul₀ (by positivity)]
    exact vu.ge.trans (mul_le_mul_of_nonneg_left (by linarith) pv.le)
  · simpa [Real.norm_of_nonneg pv.le] using q.inverse.jets.2 t (sub ht) 0 (by omega)

def Chart (g : ℝ → ℝ) (n : ℕ) (a B : ℝ) : Prop :=
  ∃ F : ℝ → ℂ, Bound (box a) n F B ∧ ∀ t ∈ box a, ‖F t‖^2 = g t

theorem prepared_pair (ha : a ∈ Ioo (0:ℝ) (1/4)) (b : 0 ≤ B) (n k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ g h u v, Prepared g a k n B h u v →
      (∀ t ∈ box 1, 0 ≤ g t) → Chart g n a L := by
  have pos : 0 < (B+1)⁻¹ := by positivity
  have smooth (y) (hy : y ∈ Icc (B+1)⁻¹ B) : ContDiffAt ℝ ∞ Real.sqrt y :=
    Real.contDiffAt_sqrt (pos.trans_le hy.1).ne'
  obtain ⟨C, p, use⟩ := bound_composition isCompact_Icc smooth n B
  refine ⟨2^n*C*(2^n*3)^k, by positivity, ?_⟩
  intro g h u v q nn
  obtain ⟨ph, maps⟩ := signs ha q nn
  obtain ⟨F, bound, sq⟩ := polynomial_pair ha q.split ph n
  have sub : box a ⊆ box (4*a) := box_mono (by linarith [ha.1])
  refine ⟨_, (use (q.inverse.restrict sub) maps).smul bound, ?_⟩
  intro t ht
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Function.comp_apply,
    Real.sq_sqrt (pos.le.trans (maps ht).1), sq, q.toMonic _ (sub ht), ← mul_assoc,
    q.cancel _ (sub ht), one_mul]

theorem finite_type (n D : ℕ) {c : ℝ} (p : 0 < c) :
    ∃ s : ℕ, ∃ a ∈ Ioo (0:ℝ) 1, ∃ B : ℝ, 0 ≤ B ∧
    ∀ g : ℝ → ℝ, Bound (box 1) s g 1 → (∀ t ∈ box 1, 0 ≤ g t) →
      (∃ i ≤ D, c ≤ ‖iteratedDeriv i g 0‖) → Chart g n a B := by
  by_contra! fail
  have select (l : ℕ) := fail l (radius l) (radius_mem l) l (Nat.cast_nonneg _)
  choose g b nn big bad using select
  obtain ⟨k, _, a, ha, prep⟩ := Preparation.scalar_preparation D c p g b big
  obtain ⟨B, pb, late⟩ := prep n
  obtain ⟨L, _, solve⟩ := prepared_pair ha pb n k
  obtain ⟨N, hN⟩ := exists_nat_ge (max L a⁻¹)
  obtain ⟨l, hl, h, u, v, q⟩ := late N
  obtain ⟨F, hf, eq⟩ := solve _ h u v q (nn l)
  have limit : max L a⁻¹ ≤ (l:ℝ) := hN.trans (by exact_mod_cast hl)
  have sub : box (radius l) ⊆ box a := by
    apply box_mono
    exact (inv_le_comm₀ (by positivity : 0 < (l:ℝ)+2) ha.1).mpr
      ((max_le_iff.mp limit).2.trans (by linarith))
  exact bad l ⟨F, (hf.restrict sub).weaken (max_le_iff.mp limit).1, fun t ht ↦ eq _ (sub ht)⟩

end Submersion.Factorization.Bony
