module

public import GlobalResolutions.FrameEmbedding
public import Mathlib.Data.Matrix.Block

@[expose] public section

/-!
# Graded blocks in one matrix algebra
-/

open Set
open scoped Matrix.Norms.Operator

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

variable {G n : Type*} [Fintype G] [DecidableEq G] [DecidableEq n]
    {a b c : G → ℕ}

/-- Put one rectangular matrix in each homogeneous piece of the chosen summands. -/
def gradedBlock (e : (Σ g, Fin (a g)) ↪ n) (f : (Σ g, Fin (b g)) ↪ n)
    (M : ∀ g, Matrix (Fin (a g)) (Fin (b g)) ℝ) : Matrix n n ℝ :=
  pad e f (Matrix.blockDiagonal' M)

variable (e : (Σ g, Fin (a g)) ↪ n) (f : (Σ g, Fin (b g)) ↪ n)
    (M : ∀ g, Matrix (Fin (a g)) (Fin (b g)) ℝ)

theorem gradedBlock_apply (g : G) (i : Fin (a g)) (j : Fin (b g)) :
    gradedBlock e f M (e ⟨g, i⟩) (f ⟨g, j⟩) = M g i j := by
  rw [gradedBlock, pad_apply, Matrix.blockDiagonal'_apply_eq]

theorem gradedBlock_support {r s : n} (h : gradedBlock e f M r s ≠ 0) :
    ∃ g i j, r = e ⟨g, i⟩ ∧ s = f ⟨g, j⟩ ∧ M g i j ≠ 0 := by
  obtain ⟨⟨g, i⟩, ⟨g', j⟩, rfl, rfl, hn⟩ := pad_support e f (Matrix.blockDiagonal' M) h
  by_cases hg : g = g'
  · subst g'
    exact ⟨g, i, j, rfl, rfl, by rwa [Matrix.blockDiagonal'_apply_eq] at hn⟩
  · exact (hn (Matrix.blockDiagonal'_apply_ne M i j hg)).elim

theorem gradedBlock_mul [Fintype n] (u : (Σ g, Fin (c g)) ↪ n)
    (N : ∀ g, Matrix (Fin (b g)) (Fin (c g)) ℝ) :
    gradedBlock e f M * gradedBlock f u N = gradedBlock e u (fun g => M g * N g) := by
  rw [gradedBlock, gradedBlock, pad_mul, ← Matrix.blockDiagonal'_mul, gradedBlock]

theorem gradedBlock_one {l : ℕ} (obj : n → Fin (l + 1)) (j : Fin (l + 1))
    (he : ∀ r, obj r = j ↔ r ∈ Set.range e) :
    gradedBlock e e (fun _ => 1) = projector obj j := by
  change pad e e (Matrix.blockDiagonal' (1 : ∀ g, Matrix (Fin (a g)) (Fin (a g)) ℝ)) = _
  rw [Matrix.blockDiagonal'_one, pad_one e obj j he]

theorem extends_gradedBlock [Fintype n] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : Set X} {U : ∀ g, X → Matrix (Fin (a g)) (Fin (b g)) ℝ}
    (h : ∀ g, Extends T (U g)) : Extends T (fun z => gradedBlock e f (fun g => U g z)) := by
  apply extends_pad
  apply extends_matrix
  rintro ⟨g, i⟩ ⟨g', j⟩
  by_cases hg : g = g'
  · subst g'
    simp only [Matrix.blockDiagonal'_apply_eq]
    exact (h g).entry i j
  · simp only [Matrix.blockDiagonal'_apply_ne (m' := fun g => Fin (a g))
      (n' := fun g => Fin (b g)) _ i j hg]
    exact extends_const _

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
