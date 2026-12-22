module

public import Submersion.Factorization.Compression.Coordinates

/-!
# Recovering the internal unit curve from a Gram factor

One nonzero row determines the unit curve near each point. Uniqueness
allows the pivot row to change without a gluing condition.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Compression

open Submersion.Interval Interval.Local.Rational GramJets
open scoped InnerProductSpace

variable {p k : ℕ} {I : Set ℝ} {G : ℝ → Op p} {w : ℝ → Space p} {C : ℝ → Mat p k}

theorem point_unit {M : Mat p k} {a : Space p} (ne : a ≠ 0)
    (g : ∀ i j, GramJets.gram M i j = a i * a j) :
    ∃ v : Space k, ‖v‖ = 1 ∧ ∀ i, row i M = a i • v := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! z
    exact ne (PiLp.ext z)
  let v := (a i)⁻¹ • row i M
  have unit : ‖v‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 2 ≠ 0)).mp
    unfold v
    rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
      row_inner, g, one_pow]
    field_simp
  refine ⟨v, unit, fun j ↦ ?_⟩
  have col : ⟪row j M, v⟫_ℝ = a j := by
    unfold v
    rw [real_inner_smul_right, row_inner, g]
    field_simp
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, row_inner, g,
    real_inner_smul_right, col, norm_smul, unit, mul_one, Real.norm_eq_abs, sq_abs]
  ring

theorem internal (d : Positive.Root I G w) (s : ContDiffOn ℝ 2 C I)
    (eq : ∀ x ∈ I, GramJets.gram (C x) = entries (G x)) :
    ∃ q : ℝ → Space k, UnitCurve I q ∧
      ∀ i, EqOn (row i ∘ C) (scalar w i • q) I := by
  have data (x) (hx : x ∈ I) : ∃ v : Space k, ‖v‖ = 1 ∧ ∀ i, row i (C x) = w x i • v :=
    point_unit (d.nz _ hx) (fun i j ↦ by rw [eq x hx, gram_entries d hx])
  choose! q unit rows using data
  refine ⟨q, ⟨d.op, ?_, unit⟩, fun i _ hx ↦ rows _ hx i⟩
  intro x hx
  obtain ⟨i, hi⟩ : ∃ i, w x i ≠ 0 := by
    by_contra! z
    exact d.nz _ hx (PiLp.ext z)
  have near := d.op.mem_nhds hx
  have a : ContDiffAt ℝ 2 (scalar w i) x :=
    ((contDiffOn_euclidean.mp d.smooth i).contDiffAt near).of_le (by simp)
  have b : ContDiffAt ℝ 2 (row i ∘ C) x := (row i).contDiff.contDiffAt.comp x (s.contDiffAt near)
  apply ContDiffAt.contDiffWithinAt
  apply ((a.inv hi).smul b).congr_of_eventuallyEq
  filter_upwards [near, a.continuousAt.eventually_ne hi] with t ht nz
  change q t = (w t i)⁻¹ • row i (C t)
  rw [rows t ht, inv_smul_smul₀ (show w t i ≠ 0 from nz)]

end Submersion.Factorization.Compression
