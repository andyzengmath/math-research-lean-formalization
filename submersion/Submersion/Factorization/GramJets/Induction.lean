module

public import Submersion.Factorization.GramJets.Schur
public import Submersion.Factorization.GramJets.Width
public import Submersion.Factorization.GramJets.Denominator

/-!
# A polynomial Gram factor in exactly twice the row dimension

Use the first diagonal polynomial as a scalar multiplier. After removing
its column product the remaining Schur matrix has one fewer row.
Cancel the scalar multiplier in the fixed even-dimensional row space.
-/

@[expose] public section

noncomputable section

namespace Submersion.Factorization.GramJets

open Polynomial Submersion.Interval

open scoped InnerProductSpace

variable {p : ℕ}

theorem polynomial_gram {M : ℝ → Mat p p} (pol : PolyMatrix M) (pos : ∀ t, PSD (M t)) :
    HasGram (Width p) M := by
  induction p with
  | zero =>
    exact ⟨fun _ _ ↦ 0, fun _ ↦ .const 0, fun _ i ↦ Fin.elim0 i⟩
  | succ p ih =>
    obtain ⟨P, eq⟩ := pol 0 0
    change ∀ t, M t 0 0 = P.eval t at eq
    by_cases zero : P = 0
    · have e (t) : M t 0 0 = 0 := by rw [eq, zero, eval_zero]
      let S : ℝ → Mat p p := fun t i j ↦ M t i.succ j.succ
      have h := ih (M := S) (fun i j ↦ pol i.succ j.succ)
        (fun t ↦ (pos t).submatrix Fin.succ)
      refine add_row h (fun _ _ ↦ 0) (fun _ ↦ .const _) ?_ ?_ ?_
      · intro t j
        rw [symmetric (pos t) j 0, zero_column (pos t) 0 (e t), zero_mul]
      · intro t i
        rw [zero_column (pos t) 0 (e t), zero_mul]
      · intro t i j
        simp [S]
    have nonneg (t) : 0 ≤ P.eval t := by
      rw [← eq]
      exact (pos t).diag_nonneg
    have ps : PolyMatrix (fun t ↦ schur (M t)) := fun i j ↦
      ((pol 0 0).mul (pol i.succ j.succ)).sub ((pol i.succ 0).mul (pol j.succ 0))
    have h := ih ps fun t ↦ schur_positive (pos t)
    apply cancel_denominator pol zero nonneg
    refine add_row h (fun i t ↦ M t i 0) (fun i ↦ pol i 0) ?_ ?_ ?_
    · intro t j
      rw [eq, symmetric (pos t) 0 j]
    · intro t i
      rw [eq, mul_comm]
    · intro t i j
      unfold schur
      rw [eq]
      ring

end Submersion.Factorization.GramJets
