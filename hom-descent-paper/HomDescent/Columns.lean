module

public import HomDescent.Matrix
public import HomDescent.TensorAction

/-!
# Assembly by input blocks and iterated coefficient transitions

A connection term on one input block determines one matrix column.
Projection through several levels acts on the coefficient tensor by the
corresponding composite of adjacent coefficient maps.
-/

@[expose] public section

noncomputable section
namespace HomDescent.Blocks

abbrev Block (B : Blocks) (n : ℕ) (i : B.I) := B.B i →L[ℂ] B.Y i n

/-- The full output of a form-degree-`k` connection term on each input block. -/
structure Columns (B : Blocks) (k : ℕ) where
  col : ∀ n i, B.Block n i →L[ℂ] B.X (n + k)
  form : ∀ n i (u : B.Block n i) j, B.form j ≠ B.form i + k → col n i u j = 0
  degree : ∀ n i (u : B.Block n i), col n i u ∈ B.grade (n + k) (B.degree i + 1)
  compat : ∀ n i (u : B.Block (n + 1) i),
    B.down (Nat.add_le_add_right (Nat.le_succ n) k) (col (n + 1) i u) =
      col n i ((B.p i (Nat.le_succ n)).comp u)

namespace Columns

variable {B : Blocks} {k : ℕ} (M : B.Columns k)

/-- Project the output of column `i` onto row `j`. -/
def matrix : B.Matrix k where
  entry n i j := (ContinuousLinearMap.proj j : B.X (n + k) →L[ℂ] B.Block (n + k) j).comp
    (M.col n i)
  form_zero n i j h := ContinuousLinearMap.ext fun u ↦ M.form n i u j h
  degree_zero n i j h := ContinuousLinearMap.ext fun u ↦ M.degree n i u j h
  entry_compat n i j u := congrFun (M.compat n i u) j

theorem matrix_entry (n : ℕ) (i j : B.I) (u : B.Block n i) :
    M.matrix.entry n i j u = M.col n i u j := rfl

theorem matrix_op (n : ℕ) (x : B.X n) : M.matrix.op n x = ∑ i, M.col n i (x i) := by
  funext j
  simp only [Matrix.op_apply, M.matrix_entry, Finset.sum_apply]

end Columns
end HomDescent.Blocks

namespace HomDescent.Tower.Coordinates

variable {T : Tower} (G : T.Coordinates)

/-- The coefficient transition through `k` adjacent levels, ending at level `n`. -/
def drop (n k : ℕ) : G.A (n + k) →L[ℂ] G.A n :=
  Nat.rec (motive := fun r ↦ G.A (n + r) →L[ℂ] G.A n)
    (ContinuousLinearMap.id ℂ (G.A n)) (fun r f ↦ f.comp (G.p (n + r))) k

theorem drop_succ (n k : ℕ) : G.drop n (k + 1) = (G.drop n k).comp (G.p (n + k)) := rfl

theorem op_down (n k : ℕ) (x : T.X (n + k)) (b : G.B) :
    G.op n (T.down (Nat.le_add_right n k) x) b =
      (G.tensor (n + k)).map (G.tensor n) (G.drop n k) (G.op (n + k) x b) := by
  induction k with
  | zero =>
    change G.op n (T.down (le_refl n) x) b =
      (G.tensor n).map (G.tensor n) (ContinuousLinearMap.id ℂ (G.A n)) (G.op n x b)
    rw [T.down_self, Projective.map_id, ContinuousLinearMap.id_apply]
  | succ k ih =>
    have step : T.down (Nat.le_add_right n (k + 1)) x =
        T.down (Nat.le_add_right n k) (T.ρ (n + k) x) :=
      (T.down_comp (Nat.le_add_right n k) (Nat.le_succ (n + k)) x).symm
    rw [step, ih, G.transition, Projective.post_apply, ContinuousLinearMap.comp_apply,
      G.drop_succ, (G.tensor (n + (k + 1))).map_comp (G.tensor (n + k)) (G.tensor n),
      ContinuousLinearMap.comp_apply]
    rfl

end HomDescent.Tower.Coordinates
