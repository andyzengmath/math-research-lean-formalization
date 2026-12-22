module

public import Submersion.Interval.Fractions.Norm
public import Submersion.Interval.Monic.Degree
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Uniform real polynomial estimates on a closed interval

A value bound on any fixed nondegenerate subinterval controls a finite
jet throughout the target interval. Lower the degree by subtracting the
left endpoint value, then estimate the quotient on the right half.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local Polynomial

variable {a c d B : ℝ} {m D : ℕ}

theorem shift_bound (ha : 0 < a) (m : ℕ) (c : ℝ) :
    Bound (window a) m (fun t ↦ t-c) (a+1+|c|) := by
  have b : Bound (window a) m id (a+1) := by
    refine ⟨fun _ _ ↦ contDiffAt_id, by positivity, ?_⟩
    intro x hx j _
    rw [iteratedDeriv_id]
    split_ifs
    · rw [Real.norm_eq_abs]
      exact (abs_le.mpr hx).trans (by linarith)
    · simpa using ha.le
    · simp; linarith
  exact b.sub (constant_bound m (Real.norm_eq_abs c).le)

def dividedPoly (P : ℝ[X]) (c : ℝ) := P /ₘ (X - C c)

theorem divided_degree (P : ℝ[X]) (c : ℝ) :
    (dividedPoly P c).natDegree = P.natDegree - 1 := by
  rw [dividedPoly, natDegree_divByMonic _ (monic_X_sub_C c), natDegree_X_sub_C]

theorem divided_identity (P : ℝ[X]) (c t : ℝ) :
    (t-c) * (dividedPoly P c).eval t = P.eval t - P.eval c := by
  have h := X_sub_C_mul_divByMonic_eq_sub_modByMonic P c
  rw [modByMonic_X_sub_C_eq_C_eval] at h
  simpa [dividedPoly] using congrArg (Polynomial.eval t) h

theorem right_half (h : c < d) {P : ℝ[X]} (p : ∀ t ∈ Icc c d, |P.eval t| ≤ B) :
    ∀ t ∈ Icc ((c+d)/2) d, |(dividedPoly P c).eval t| ≤ (B+B) / ((d-c)/2) := by
  intro t ht
  have l := ht.1
  have b := (abs_sub (P.eval t) (P.eval c)).trans
    (add_le_add (p t ⟨by linarith, ht.2⟩) (p c (left_mem_Icc.mpr h.le)))
  rw [← divided_identity, abs_mul, abs_of_pos (show 0 < t-c by linarith)] at b
  rw [le_div_iff₀ (by linarith), mul_comm]
  exact (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans b

theorem polynomial_jets_aux (ha : 0 < a) (m D : ℕ) (h : c < d) (pb : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ P : ℝ[X], P.natDegree ≤ D → (∀ t ∈ Icc c d, |P.eval t| ≤ B) →
      Bound (window a) m (fun t ↦ P.eval t) K := by
  induction D generalizing c B with
  | zero =>
    refine ⟨B, pb, fun P deg p ↦ ?_⟩
    have e : (fun t ↦ P.eval t) = fun _ ↦ P.eval c := by
      rw [eq_C_of_natDegree_eq_zero (by omega : P.natDegree = 0)]
      simp
    rw [e]
    exact constant_bound m (by rw [Real.norm_eq_abs]; exact p c (left_mem_Icc.mpr h.le))
  | succ D ih =>
    obtain ⟨K, pk, hk⟩ := ih (c := (c+d)/2) (B := (B+B)/((d-c)/2))
      (by linarith) (div_nonneg (by positivity) (by linarith))
    refine ⟨2^m * (a+1+|c|) * K + B, by positivity, fun P deg p ↦ ?_⟩
    have b := hk (dividedPoly P c) (by rw [divided_degree]; omega) (right_half h p)
    have l : ‖P.eval c‖ ≤ B := by
      rw [Real.norm_eq_abs]
      exact p c (left_mem_Icc.mpr h.le)
    simpa only [smul_eq_mul, divided_identity, sub_add_cancel] using
      ((shift_bound ha m c).smul b).add (constant_bound m l)

theorem polynomial_jets (ha : 0 < a) (m D : ℕ) (pb : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ P : ℝ[X], P.natDegree ≤ D → (∀ t ∈ window a, |P.eval t| ≤ B) →
      Bound (window a) m (fun t ↦ P.eval t) K :=
  polynomial_jets_aux ha m D (by linarith : -a < a) pb

end Submersion.Interval.Fractions
