module

public import GlobalResolutions.CEPresentation
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Signed unshuffles of CE words

Each position goes to the left subword on `true` and to the right on
`false`. Assignments distinguish repeated letters and preserve the order
inside each subword. The inversion exponent and the tensor evaluation
exponent are kept separate.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {G : ℕ → Type*} {n : ℕ}

def wordWt (w : Fin n → Σ i, G i) : ℤ :=
  ∑ j, degree (w j).1

def leftWt (w : Fin n → Σ i, G i) (c : Fin n → Bool) : ℤ :=
  ∑ j, if c j = true then degree (w j).1 else 0

def rightWt (w : Fin n → Σ i, G i) (c : Fin n → Bool) : ℤ :=
  ∑ j, if c j = false then degree (w j).1 else 0

/-- Each right letter passes the later left letters exactly once. -/
def cross (w : Fin n → Σ i, G i) (c : Fin n → Bool) : ℤ :=
  ∑ j, ∑ i, if i < j ∧ c i = false ∧ c j = true then
    degree (w i).1 * degree (w j).1 else 0

theorem leftWt_snoc (w : Fin n → Σ i, G i) (x : Σ i, G i) (c : Fin n → Bool) (b : Bool) :
    leftWt (Fin.snoc w x) (Fin.snoc c b) =
      leftWt w c + if b = true then degree x.1 else 0 := by
  simp only [leftWt, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- The last letter contributes precisely its crossings with the earlier right letters
when assigned to the left. -/
theorem cross_snoc (w : Fin n → Σ i, G i) (x : Σ i, G i) (c : Fin n → Bool) (b : Bool) :
    cross (Fin.snoc w x) (Fin.snoc c b) =
      cross w c + if b = true then rightWt w c * degree x.1 else 0 := by
  unfold cross
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro j _
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.castSucc_lt_castSucc_iff,
      (Fin.castSucc_lt_last j).not_gt, false_and, ite_false, add_zero]
  · rw [Fin.sum_univ_castSucc]
    cases b <;> simp [rightWt, Finset.sum_mul, ite_mul]

end GlobalResolutions.Kernel.CE
