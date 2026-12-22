module

public import GlobalResolutions.BarMatrixCoeffBlock

@[expose] public section

/-!
# Inverses on a single object block

Extending a block by the identity on its complement gives an ambient
matrix. Projecting its inverse back to the block preserves internal degree
zero and reverses the intertwining equation.
-/

open GlobalResolutions.Kernel.Twist.Grading

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {n : Type*} [Fintype n] [DecidableEq n] {l : ℕ}
    {obj : n → Fin (l + 1)} {a : Fin (l + 1)} {grade : n → ℤ}

/-- The inverse commutes with the diagonal projection onto each joint
object and grade, so every nonzero entry preserves both labels. -/
private theorem inverse_mem_shift_zero {M U : Matrix n n ℝ}
    (hM : M ∈ shift obj grade 0 0) (hleft : M * U = 1) (hright : U * M = 1) :
    U ∈ shift obj grade 0 0 := by
  let V : (Matrix n n ℝ)ˣ := ⟨M, U, hleft, hright⟩
  intro r c hrc
  let d (i : n) : ℝ := if obj i = obj r ∧ grade i = grade r then 1 else 0
  have hV : Commute (V : Matrix n n ℝ) (Matrix.diagonal d) := by
    change M * Matrix.diagonal d = Matrix.diagonal d * M
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hm : M i j = 0
    · rw [hm, zero_mul, mul_zero]
    obtain ⟨ho, hg⟩ := hM i j hm
    have he : obj i = obj j := Fin.ext (by omega)
    simp [d, he, sub_eq_zero.mp hg, mul_comm]
  have hU : U * Matrix.diagonal d = Matrix.diagonal d * U := hV.units_inv_left
  have h := congrFun (congrFun hU r) c
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  by_cases he : obj c = obj r ∧ grade c = grade r
  · simp [he.1, he.2]
  · exact (hrc (by simpa [d, he] using h.symm)).elim

/-- Restrict the ambient inverse to the chosen object. Both inverse
products equal its projector, including when the summand is empty. -/
theorem block_inverse {R U : Matrix n n ℝ}
    (hblock : R ∈ matrixBlock obj a a) (hg : R ∈ shift obj grade 0 0)
    (hleft : (1 + (R - projector obj a)) * U = 1)
    (hright : U * (1 + (R - projector obj a)) = 1) :
    let e := projector obj a
    let S := e * U
    S ∈ matrixBlock obj a a ∧ S ∈ shift obj grade 0 0 ∧ R * S = e ∧ S * R = e := by
  have he := projector_mem_shift obj grade a
  have hU := inverse_mem_shift_zero
    (Submodule.add_mem _ one_mem_shift (Submodule.sub_mem _ hg he)) hleft hright
  have hS : projector obj a * U ∈ shift obj grade 0 0 := by
    simpa using mul_mem_shift he hU
  refine ⟨?_, hS, ?_, ?_⟩
  · intro r c hrc
    have ho := (hS r c hrc).1
    have heq : obj c = obj r := Fin.ext (by omega)
    rw [projector, Matrix.diagonal_mul] at hrc
    by_cases hr : obj r = a
    · exact ⟨hr, heq.trans hr⟩
    · exact (hrc (by simp [hr])).elim
  · have h : projector obj a * (1 + (R - projector obj a)) = R := by
      rw [mul_add, mul_one, mul_sub, projector_mul_of_mem_matrixBlock hblock,
        projector_mul_self, add_comm, sub_add_cancel]
    rw [← mul_assoc, mul_projector_of_mem_matrixBlock hblock, ← h, mul_assoc, hleft, mul_one]
  · have h : (1 + (R - projector obj a)) * projector obj a = R := by
      rw [add_mul, one_mul, sub_mul, mul_projector_of_mem_matrixBlock hblock,
        projector_mul_self, add_comm, sub_add_cancel]
    rw [← h, ← mul_assoc, mul_assoc (projector obj a) U, hright, mul_one, projector_mul_self]

/-- An inverse in the object block intertwines in the opposite direction. -/
theorem block_inverse_intertwines {R S D₀ D₁ : Matrix n n ℝ}
    (h₀ : D₀ ∈ matrixBlock obj a a) (h₁ : D₁ ∈ matrixBlock obj a a)
    (hRS : R * S = projector obj a) (hSR : S * R = projector obj a)
    (hD : R * D₁ = D₀ * R) : S * D₀ = D₁ * S := by
  calc
    S * D₀ = S * (D₀ * (R * S)) := by rw [hRS, mul_projector_of_mem_matrixBlock h₀]
    _ = S * ((R * D₁) * S) := by rw [hD, mul_assoc D₀]
    _ = (S * R) * D₁ * S := by simp only [mul_assoc]
    _ = D₁ * S := by rw [hSR, projector_mul_of_mem_matrixBlock h₁]

end GlobalResolutions.Kernel.Bar
