module

public import Submersion.Factorization.GramJets.Quadratic
public import Submersion.Interval.Fractions.Locations
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Cancellation of an arbitrary nonnegative scalar denominator

A real root of a nonnegative polynomial is a double root or higher.
Removing each pair of factors preserves positivity of the residual
polynomial, including at roots of higher multiplicity.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.GramJets

open Polynomial Submersion.Interval.Local Submersion.Interval.Local.Rational
open scoped InnerProductSpace

variable {P : ℝ[X]} {z β : ℝ} {ι : Type} {M : ℝ → ι → ι → ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem double_root (p : ∀ t, 0 ≤ P.eval t) (e : P.eval z = 0) :
    quadratic z 0 ∣ P := by
  have m : IsLocalMin (fun t ↦ P.eval t) z :=
    Eventually.of_forall fun t ↦ e.trans_le (p t)
  have d := m.hasDerivAt_eq_zero (P.hasDerivAt z)
  obtain ⟨Q, q⟩ := dvd_iff_isRoot.mpr (show P.IsRoot z from e)
  rw [q, derivative_mul, derivative_X_sub_C] at d
  have qe : Q.eval z = 0 := by simpa using d
  obtain ⟨R, r⟩ := dvd_iff_isRoot.mpr (show Q.IsRoot z from qe)
  exact ⟨R, by simp [q, r, quadratic, sq, mul_assoc]⟩

theorem peel (p : ∀ t, 0 ≤ P.eval t) (d : 0 < P.natDegree) :
    ∃ z β : ℝ, 0 ≤ β ∧ quadratic z β ∣ P := by
  obtain ⟨F, f, i, div⟩ := exists_monic_irreducible_factor P (not_isUnit_of_natDegree_pos _ d)
  by_cases h : F.natDegree = 1
  · let z := -F.coeff 0
    have e : F.eval z = 0 := by
      have t := congrArg (Polynomial.eval z) (f.eq_X_add_C h)
      simpa [z] using t
    exact ⟨z, 0, le_rfl, double_root p (eval_eq_zero_of_dvd_of_eval_eq_zero div e)⟩
  have high := i.natDegree_le_two
  have low := i.natDegree_pos
  obtain ⟨z, β, pb, eq⟩ := Interval.Fractions.complete_square f i (by omega)
  have g : F = quadratic z β := ext_eval fun t ↦
    (congrFun eq t).trans (quadratic_value z β t).symm
  exact ⟨z, β, pb.le, g ▸ div⟩

theorem positive_tail {Q : ℝ[X]} (p : ∀ t, 0 ≤ (quadratic z β * Q).eval t) :
    ∀ t, 0 ≤ Q.eval t := by
  intro t
  have avoid : ∀ᶠ x in 𝓝[≠] t, x ≠ z := by
    by_cases h : t = z
    · subst t
      exact self_mem_nhdsWithin
    exact eventually_ne_nhdsWithin h
  apply ge_of_tendsto (Q.continuous.continuousAt.continuousWithinAt (s := {t}ᶜ))
  filter_upwards [avoid] with x hx
  have s := p x
  rw [eval_mul, quadratic_value, quad] at s
  exact nonneg_of_mul_nonneg_right s
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) (sq_nonneg _))

theorem HasGram.cancel_real (p : PolyMatrix M)
    (h : HasGram E (fun t i j ↦ (t-z)^2 * M t i j)) : HasGram E M := by
  obtain ⟨F, hf, eq⟩ := h
  have root (i) : F i z = 0 := by simpa using eq z i i
  choose G g e using fun i ↦ (hf i).divide z
  refine ⟨G, g, fun t i j ↦ ?_⟩
  obtain ⟨U, u⟩ := (g i).inner (g j)
  obtain ⟨V, v⟩ := p i j
  have id : U = V := by
    apply eq_of_infinite_eval_eq
    apply (Ioi_infinite z).mono
    intro x hx
    change U.eval x = V.eval x
    rw [← u, ← v]
    have a := eq x i j
    simp only [e i x, e j x, root, add_zero, real_inner_smul_left, real_inner_smul_right,
      sq, mul_assoc] at a
    have ne := (sub_pos.mpr (show z < x from hx)).ne'
    exact mul_left_cancel₀ ne (mul_left_cancel₀ ne a)
  exact (u t).trans (id.symm ▸ (v t).symm)

theorem cancel_positive_constant (p : 0 < z)
    (h : HasGram E (fun t i j ↦ z * M t i j)) : HasGram E M := by
  obtain ⟨F, hf, e⟩ := h
  refine ⟨_, fun i ↦ (hf i).smul (Scalar.const (√z)⁻¹), fun t i j ↦ ?_⟩
  rw [real_inner_smul_left, real_inner_smul_right, e, ← mul_assoc, ← sq, inv_pow,
    Real.sq_sqrt p.le, inv_mul_cancel_left₀ p.ne']

theorem cancel_denominator [Fintype ι] (p : PolyMatrix M) (ne : P ≠ 0)
    (pos : ∀ t, 0 ≤ P.eval t) (h : HasGram (Twin E) (fun t i j ↦ P.eval t * M t i j)) :
    HasGram (Twin E) M := by
  generalize e : P.natDegree = n
  induction n using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    by_cases low : P.natDegree = 0
    · have c := eq_C_of_natDegree_eq_zero low
      have a : 0 < P.coeff 0 := by
        apply lt_of_le_of_ne
        · have l := pos 0
          rwa [c, eval_C] at l
        · exact fun z ↦ ne (by rw [c, ← z, map_zero])
      apply cancel_positive_constant a
      rw [c] at h
      simpa only [eval_C] using h
    obtain ⟨z, β, pb, Q, eq⟩ := peel pos (by omega)
    have q : Q ≠ 0 := fun zero ↦ ne (by rw [eq, zero, mul_zero])
    have sq : quadratic z β ≠ 0 := fun zero ↦ ne (by rw [eq, zero, zero_mul])
    rw [eq] at e pos h
    rw [natDegree_mul sq q, quadratic_degree] at e
    apply ih Q.natDegree (by omega) q (positive_tail pos) _ rfl
    have poly : PolyMatrix (fun t i j ↦ Q.eval t * M t i j) :=
      fun i j ↦ Scalar.mul ⟨Q, fun _ ↦ rfl⟩ (p i j)
    simp only [eval_mul, quadratic_value, mul_assoc] at h
    rcases pb.eq_or_lt with rfl | pb
    · apply HasGram.cancel_real (z := z) poly
      simpa [quad] using h
    exact HasGram.cancel_quad poly pb h

end Submersion.Factorization.GramJets
