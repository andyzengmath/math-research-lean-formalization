module

public import Submersion.Factorization.GramJets.Vectors
public import Submersion.Interval.Fractions.PolynomialJets
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Polynomial division for the Gram cancellation step

The residue of a polynomial vector modulo a monic quadratic has two
constant vector coefficients. A scalar affine function divisible by
the same quadratic is identically zero.
-/

@[expose] public section

noncomputable section

namespace Submersion.Factorization.GramJets

open Polynomial Submersion.Interval.Local Submersion.Interval.Fractions

variable {E : Type} [AddCommGroup E] [Module ℝ E] {f : ℝ → E}
  {z β u v : ℝ}

def quadratic (z β : ℝ) : ℝ[X] := (X-C z)^2+C (β^2)

theorem quadratic_value (z β t : ℝ) : (quadratic z β).eval t = quad z β t := by
  simp [quadratic, quad]

theorem quadratic_degree (z β : ℝ) : (quadratic z β).natDegree = 2 := by
  rw [quadratic, natDegree_add_C, natDegree_pow, natDegree_X_sub_C, mul_one]

theorem quadratic_monic (z β : ℝ) : (quadratic z β).Monic :=
  ((monic_X_sub_C z).pow 2).add_of_left
    (degree_lt_degree (by rw [natDegree_C, natDegree_pow, natDegree_X_sub_C]; decide))

theorem VectorPoly.divide (p : VectorPoly f) (z : ℝ) :
    ∃ g, VectorPoly g ∧ ∀ t, f t = (t-z) • g t + f z := by
  induction p with
  | term P x =>
    refine ⟨_, .term (dividedPoly P z) x, fun t ↦ ?_⟩
    rw [smul_smul, divided_identity, sub_smul, sub_add_cancel]
  | add _ _ hl hr =>
    obtain ⟨_, l, le⟩ := hl
    obtain ⟨_, r, re⟩ := hr
    refine ⟨_, l.add r, fun t ↦ ?_⟩
    dsimp only
    rw [le t, re t, smul_add, add_add_add_comm]

theorem scalar_remainder (P : ℝ[X]) (z β : ℝ) :
    ∃ (Q : ℝ[X]) (a b : ℝ), ∀ t, P.eval t = quad z β t * Q.eval t + (a+(t-z)*b) := by
  let R := quadratic z β
  have d : R.natDegree = 2 := quadratic_degree _ _
  have ne : R ≠ 1 := fun e ↦ by simp [e] at d
  have h := P.natDegree_modByMonic_lt (quadratic_monic z β) ne
  change (P %ₘ R).natDegree < R.natDegree at h
  let S := P %ₘ R
  have l : S.natDegree ≤ 1 := by unfold S; omega
  refine ⟨P /ₘ R, S.eval z, S.coeff 1, fun t ↦ ?_⟩
  have e : S.eval t = S.eval z + (t-z)*S.coeff 1 := by
    have b (x : ℝ) := eval_eq_sum_range' (show S.natDegree < 2 by omega) x
    rw [b, b]
    simp [Finset.sum_range_succ]
    ring
  have k : S.eval t + quad z β t * (P /ₘ R).eval t = P.eval t := by
    rw [← quadratic_value, ← eval_mul, ← eval_add]
    exact congrArg (Polynomial.eval t) (modByMonic_add_div P R)
  rw [← k, e, add_comm]

theorem VectorPoly.modulo (p : VectorPoly f) (z β : ℝ) :
    ∃ (g : ℝ → E) (A B : E), VectorPoly g ∧
      ∀ t, f t = quad z β t • g t + (A + (t-z) • B) := by
  induction p with
  | term P v =>
    obtain ⟨Q, a, b, eq⟩ := scalar_remainder P z β
    refine ⟨_, a • v, b • v, .term Q v, fun t ↦ ?_⟩
    dsimp only
    rw [eq]
    module
  | add _ _ hl hr =>
    obtain ⟨_, A, B, l, le⟩ := hl
    obtain ⟨_, C, D, r, re⟩ := hr
    refine ⟨_, A+C, B+D, l.add r, fun t ↦ ?_⟩
    dsimp only
    rw [le t, re t]
    module

theorem affine_zero {g : ℝ → ℝ} (s : Scalar g)
    (e : ∀ t, u + (t-z)*v = quad z β t * g t) : u = 0 ∧ v = 0 := by
  obtain ⟨P, p⟩ := s
  let R : ℝ[X] := C u + (X-C z) * C v
  have l : R.natDegree ≤ 1 :=
    (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_mul_C_le ..).trans (by simp)))
  have h : R = quadratic z β * P := by
    apply ext_eval
    intro t
    simpa only [R, eval_add, eval_mul, eval_sub, eval_X, eval_C, quadratic_value, p] using e t
  have zero : R = 0 := by
    by_contra n
    have b := natDegree_le_of_dvd (show quadratic z β ∣ R from ⟨P, h⟩) n
    rw [quadratic_degree] at b
    omega
  have r (t : ℝ) : u+(t-z)*v = 0 := by
    have he := congrArg (Polynomial.eval t) zero
    simpa [R] using he
  exact ⟨by simpa using r z, by linarith [r z, r (z+1)]⟩

end Submersion.Factorization.GramJets
