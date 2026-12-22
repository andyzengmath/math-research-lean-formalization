module

public import Submersion.Factorization.GramJets.Degree
public import Submersion.Interval.Fractions.PolynomialJets

/-!
# Uniform estimates for the polynomial Gram approximation

On the unit window an entry of the polynomial row factor is bounded
by the square root of the diagonal bound. Polynomial jet interpolation
controls all center derivatives without a lower eigenvalue estimate.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.GramJets

open Polynomial Submersion.Interval Interval.Local Interval.Fractions

variable {p n m : ℕ} {Q : Mat p n} {B : ℝ}

theorem gram_entry (Q : Mat p n) (i j) : (Q i j)^2 ≤ gram Q i i := by
  unfold gram
  simp only [← sq]
  exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)

theorem polynomial_bound (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ E : ℝ, 0 < E → ∀ P : ℝ[X], P.natDegree ≤ m →
      (∀ t ∈ window 1, (P.eval t)^2 ≤ 3*E) →
      Bound (window 1) m (fun t ↦ P.eval t) (K * √E) := by
  obtain ⟨K, k, h⟩ := polynomial_jets zero_lt_one m m (Real.sqrt_nonneg 3)
  refine ⟨K, k, ?_⟩
  intro E e P d b
  have p := Real.sqrt_pos_of_pos e
  let R := C (√E)⁻¹ * P
  have l (t) (ht : t ∈ window 1) : |R.eval t| ≤ √3 := by
    rw [show R = C (√E)⁻¹ * P from rfl, eval_C_mul, abs_mul, abs_of_pos (inv_pos.mpr p),
      inv_mul_le_iff₀ p, mul_comm, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact b t ht)
  have u := bound_scale (h R ((natDegree_C_mul_le ..).trans d) l) p.le
  simpa only [R, eval_C_mul, smul_eq_mul, mul_inv_cancel_left₀ p.ne', mul_comm (√E) K] using u

theorem polynomial_approximation (p m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (E : ℝ), 0 < E → ∀ M : ℝ → Mat p p,
      PolyMatrix M → (∀ t, PSD (M t)) → Diagonal m M →
      (∀ t ∈ window 1, ∀ i, M t i i ≤ 3*E) →
      ∃ Q : ℝ → Mat p (2*p), ContDiff ℝ ∞ Q ∧ (∀ t, gram (Q t) = M t) ∧
        Bound (window 1) m Q (K * √E) := by
  obtain ⟨K, k, h⟩ := polynomial_bound m
  refine ⟨K, k, ?_⟩
  intro E e M pol pos diag val
  obtain ⟨Q, d, eq⟩ := fixed_width pol pos diag
  refine ⟨evaluation Q, contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ smooth_eval (Q i j),
    eq, Bound.pi (by positivity) fun i ↦ Bound.pi (by positivity) fun j ↦
      h E e (Q i j) (d i j) ?_⟩
  intro t ht
  have le := gram_entry (evaluation Q t) i j
  rw [eq] at le
  exact le.trans (val t ht i)

end Submersion.Factorization.GramJets
