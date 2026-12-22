module

public import HomDescent.Blocks

/-!
# Finite assembly of connection terms

The entries of the form-degree-`k` term of Section 5.1 act between operator
blocks. Each row is a finite sum of continuous linear maps, with bounds
allowed to depend on the level.
-/

@[expose] public section

noncomputable section
namespace HomDescent.Blocks

variable (B : Blocks)

/-- Retain precisely the blocks of form degree strictly below `q`. -/
def cutoff (n q : ℕ) : Submodule ℂ (B.X n) where
  carrier := {x | ∀ i, q ≤ B.form i → x i = 0}
  zero_mem' _ _ := rfl
  add_mem' {x y} hx hy i hi := by
    change x i + y i = 0
    rw [hx i hi, hy i hi, add_zero]
  smul_mem' c x hx i hi := by
    change c • x i = 0
    rw [hx i hi, smul_zero]

/-- An entry goes from input block `i` to output block `j`. The form degree
and level increase by `k`, while the total cochain degree increases by one. -/
structure Matrix (k : ℕ) where
  entry : ∀ (n : ℕ) (i j : B.I),
    (B.B i →L[ℂ] B.Y i n) →L[ℂ] (B.B j →L[ℂ] B.Y j (n + k))
  form_zero : ∀ n i j, B.form j ≠ B.form i + k → entry n i j = 0
  degree_zero : ∀ n i j, B.degree j ≠ B.degree i + 1 → entry n i j = 0
  entry_compat : ∀ n i j (f : B.B i →L[ℂ] B.Y i (n + 1)),
    (B.p j (Nat.add_le_add_right (Nat.le_succ n) k)).comp (entry (n + 1) i j f) =
      entry n i j ((B.p i (Nat.le_succ n)).comp f)

namespace Matrix

variable {B} {k : ℕ} (M : B.Matrix k)

def op (n : ℕ) : B.X n →L[ℂ] B.X (n + k) :=
  ContinuousLinearMap.pi fun j ↦
    ∑ i : B.I, (M.entry n i j).comp
      (ContinuousLinearMap.proj i : B.X n →L[ℂ] (B.B i →L[ℂ] B.Y i n))

theorem op_apply (n : ℕ) (x : B.X n) (j : B.I) :
    M.op n x j = ∑ i : B.I, M.entry n i j (x i) := by
  simp only [op, ContinuousLinearMap.pi_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]

theorem degree (n : ℕ) (d : ℤ) (x : B.X n) (hx : x ∈ B.grade n d) :
    M.op n x ∈ B.grade (n + k) (d + 1) := by
  intro j hj
  rw [op_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : B.degree i = d
  · have h : B.degree j ≠ B.degree i + 1 := by simpa only [hi] using hj
    rw [M.degree_zero n i j h, zero_apply]
  · rw [hx i hi, map_zero]

theorem compat (n : ℕ) (x : B.X (n + 1)) :
    B.down (Nat.add_le_add_right (Nat.le_succ n) k) (M.op (n + 1) x) =
      M.op n (B.down (Nat.le_succ n) x) := by
  funext j
  rw [down, post_apply, op_apply, op_apply, ContinuousLinearMap.comp_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  exact M.entry_compat n i j (x i)

theorem preserves (M : B.Matrix 0) (n q : ℕ) (x : B.X n) (hx : x ∈ B.cutoff n q) :
    M.op n x ∈ B.cutoff n q := by
  intro j hj
  rw [op_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : B.form j = B.form i + 0
  · have hi : q ≤ B.form i := by simpa only [h, Nat.add_zero] using hj
    rw [hx i hi, map_zero]
  · rw [M.form_zero n i j h, zero_apply]

end Matrix
end HomDescent.Blocks
