module

public import Submersion.Factorization.Bony.Extension
public import Submersion.Factorization.Density.Four

/-!
# Two finite-order squares and four smooth squares

The finite-order witnesses are allowed to change with the order.
The density and parity argument converts them to a single smooth
four-tuple on the requested interval.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Bony

open Submersion.Interval Interval.Windows

variable {f : ℝ → ℝ}

theorem unit_input (smooth : ContDiff ℝ ∞ f) (compact : HasCompactSupport f)
    (nn : ∀ t, 0 ≤ f t) (s : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∃ B : ℝ, 0 < B ∧ Input (B⁻¹ • (fun t ↦ f (R*t))) s := by
  obtain ⟨C, bound⟩ := compact.isCompact.isBounded.exists_norm_le
  let R := |C|+1
  have p : 0 < R := by unfold R; positivity
  let g (t : ℝ) := f (R*t)
  have sg : ContDiff ℝ ∞ g := smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun t ↦ R*t))
  obtain ⟨A, a, b⟩ := compact_derivatives (K := core) isCompact_Icc
    (fun _ _ ↦ sg.contDiffAt) s
  have q : 0 < A+1 := by positivity
  refine ⟨R, p, A+1, q, sg.const_smul (A+1)⁻¹, fun _ ↦
    mul_nonneg (by positivity) (nn _), ?_, zero_le_one, ?_⟩
  · intro t ht
    have ne : f (R*t) ≠ 0 := by
      intro z
      apply ht
      simp only [Pi.smul_apply, z, smul_zero]
    have l := bound _ (subset_tsupport f (show R*t ∈ Function.support f from ne))
    rw [norm_mul, Real.norm_of_nonneg p.le, Real.norm_eq_abs] at l
    apply abs_le.mp
    exact (mul_le_mul_iff_right₀ p).mp (l.trans (by
      rw [mul_one]
      exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  · intro t ht i hi
    change ‖iteratedDeriv i ((A+1)⁻¹ • g) t‖ ≤ 1
    rw [iteratedDeriv_const_smul (sg.contDiffAt.of_le (by simp)), norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr q).le, inv_mul_le_iff₀ q, mul_one,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (b t ht _ hi).trans (le_add_of_nonneg_right zero_le_one)

theorem complex_lift (smooth : ContDiff ℝ ∞ f) (compact : HasCompactSupport f)
    (nn : ∀ t, 0 ≤ f t) (n : ℕ) :
    ∃ u : ℝ → ℂ, ContDiff ℝ n u ∧ ∀ t, ‖u t‖^2 = f t := by
  obtain ⟨s, find⟩ := cover_exists (n+1) (n+1+2) (by omega) (by omega)
  obtain ⟨R, p, B, q, h⟩ := unit_input smooth compact nn s
  obtain ⟨σ, A, c, a, pc, data⟩ := find _ h
  obtain ⟨K, k, F, good⟩ := glue data a pc (by omega) (by omega)
  obtain ⟨u, su, eq⟩ := extend h data.gauge k data.off good
  have s' : ContDiff ℝ n u := su.of_le (by exact_mod_cast Nat.le_succ n)
  refine ⟨fun t ↦ √B • u (t/R), (s'.comp (f := fun t ↦ t/R) (by fun_prop)).const_smul _, ?_⟩
  intro t
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt q.le, eq,
    Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ q.ne', mul_div_cancel₀ _ p.ne']

/-- The finite-order input required in §2, for each compact smooth function on the line. -/
theorem finite_pairs (f : ℝ → ℝ) (smooth : ContDiff ℝ ∞ f) (compact : HasCompactSupport f)
    (nn : ∀ t, 0 ≤ f t) : FinitePairs f := by
  intro n
  obtain ⟨u, reg, eq⟩ := complex_lift smooth compact nn n
  refine ⟨![Complex.reCLM ∘ u, Complex.imCLM ∘ u], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact Complex.reCLM.contDiff.comp reg
    · exact Complex.imCLM.contDiff.comp reg
  · intro x
    rw [← eq, Complex.sq_norm, Complex.normSq_apply, Fin.sum_univ_two]
    simp [sq]

/-- Theorem I of the factorization paper, including flatness of the four factors. -/
theorem four_squares : FourSquares :=
  Density.four_squares_of_finite_pairs finite_pairs

end Submersion.Factorization.Bony
