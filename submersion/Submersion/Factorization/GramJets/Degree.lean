module

public import Submersion.Factorization.GramJets.Induction
public import Mathlib.Analysis.Polynomial.Basic
public import Submersion.Interval.Fractions.Pivot

/-!
# Polynomial Gram factors of degree at most half the diagonal bound

A coordinate square is dominated on the whole real line by the
corresponding diagonal entry. Polynomial growth therefore bounds each
coordinate degree, even in the presence of singularities.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.GramJets

open Polynomial Submersion.Interval Submersion.Interval.Local.Rational
open scoped InnerProductSpace

variable {p m : ℕ}

theorem degree_of_square_le {P Q : ℝ[X]} (d : P.natDegree ≤ 2*m)
    (b : ∀ t, (Q.eval t)^2 ≤ P.eval t) : Q.natDegree ≤ m := by
  by_contra! h
  have ne : Q ≠ 0 := fun e ↦ by simp [e] at h
  have lt : P.degree < (Q^2).degree :=
    degree_lt_degree (by rw [natDegree_pow]; omega)
  have small := (P.isLittleO_atTop_of_degree_lt (Q^2) lt).def
    (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨x, hx, nx⟩ := (small.and (eventually_atTop_not_isRoot ne)).exists
  have pos := sq_pos_of_ne_zero (show Q.eval x ≠ 0 from nx)
  rw [eval_pow, Real.norm_of_nonneg (pos.le.trans (b x)), Real.norm_of_nonneg pos.le] at hx
  linarith [b x]

def gram {n : ℕ} (Q : Mat p n) : Mat p p :=
  fun i j ↦ ∑ k, Q i k * Q j k

def Diagonal (m : ℕ) (M : ℝ → Mat p p) : Prop :=
  ∀ i, ∃ P : ℝ[X], P.natDegree ≤ 2*m ∧ ∀ t, M t i i = P.eval t

/-- Real fixed-width polynomial Gram factorization, including globally
singular polynomial matrices. -/
theorem fixed_width {M : ℝ → Mat p p} (pol : PolyMatrix M) (pos : ∀ t, PSD (M t))
    (diag : Diagonal m M) :
    ∃ Q : Fin p → Fin (2*p) → ℝ[X], (∀ i j, (Q i j).natDegree ≤ m) ∧
      ∀ t, gram (Fractions.evaluation Q t) = M t := by
  obtain ⟨F, hf, eq⟩ := polynomial_gram pol pos
  let D := fun i t ↦ realColumns p (F i t)
  have inner (i j t) : ⟪D i t, D j t⟫_ℝ = M t i j := by
    rw [show D i t = realColumns p (F i t) from rfl, show D j t = realColumns p (F j t) from rfl,
      LinearIsometryEquiv.inner_map_map, eq]
  have poly (i k) : Scalar (fun t ↦ (D i t).ofLp k) :=
    ((hf i).map (realColumns p).toLinearEquiv.toLinearMap).test
      (EuclideanSpace.proj k).toLinearMap
  unfold Scalar at poly
  choose Q hq using poly
  refine ⟨Q, fun i k ↦ ?_, ?_⟩
  · obtain ⟨P, d, ep⟩ := diag i
    refine degree_of_square_le d fun t ↦ ?_
    rw [← ep, ← inner i i, real_inner_self_eq_norm_sq, ← hq i k t]
    have l := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (D i t) k) 2
    simpa only [Real.norm_eq_abs, sq_abs] using l
  intro t
  funext i j
  rw [← inner i j, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Real.inner_apply]
    exact (congrArg₂ (· * ·) (hq i k t) (hq j k t)).symm

end Submersion.Factorization.GramJets
