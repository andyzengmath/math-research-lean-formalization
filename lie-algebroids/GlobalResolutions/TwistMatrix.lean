module

public import GlobalResolutions.OrderedProduct
public import Mathlib.Data.Matrix.Basic

@[expose] public section

/-!
# Matrix entries in a graded direct sum

The two integer shifts measure movement between the summands of the
direct sum and movement in the internal grading. They add on every
nonzero contribution to a matrix product, with the given factor order.
-/

namespace GlobalResolutions.Kernel.Twist.Grading

variable {n : Type*} {k N : ℕ}

/-- The subspace of matrices with a prescribed object shift and internal degree. -/
def shift (obj : n → Fin (k + 1)) (grade : n → ℤ) (s t : ℤ) :
    Submodule ℝ (Matrix n n ℝ) where
  carrier := {M | ∀ r c, M r c ≠ 0 →
    ((obj r).val : ℤ) - (obj c).val = s ∧ grade r - grade c = t}
  zero_mem' := fun _ _ h => (h rfl).elim
  add_mem' := by
    intro M L hM hL r c h
    by_cases hm : M r c = 0
    · exact hL r c (by simpa [Matrix.add_apply, hm] using h)
    · exact hM r c hm
  smul_mem' := by
    intro a M hM r c h
    exact hM r c (fun hm => h (by rw [Matrix.smul_apply, hm, smul_zero]))

variable {obj : n → Fin (k + 1)} {grade : n → ℤ} {s t s' t' : ℤ}

/-- The largest possible object shift fixes both endpoints. -/
theorem endpoints {M : Matrix n n ℝ} (hM : M ∈ shift obj grade k t)
    (r c : n) (h : M r c ≠ 0) :
    obj r = Fin.last k ∧ obj c = 0 ∧ grade r - grade c = t := by
  obtain ⟨ho, hg⟩ := hM r c h
  refine ⟨Fin.ext ?_, Fin.ext ?_, hg⟩ <;> simp only [Fin.val_last, Fin.val_zero] <;> omega

variable [Fintype n]

/-- A nonzero product entry has a common intermediate index. -/
theorem mul_mem_shift {M L : Matrix n n ℝ}
    (hM : M ∈ shift obj grade s t) (hL : L ∈ shift obj grade s' t') :
    M * L ∈ shift obj grade (s + s') (t + t') := by
  intro r c h
  rw [Matrix.mul_apply] at h
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h₁, h₂⟩ := hM r i (left_ne_zero_of_mul hi)
  obtain ⟨h₃, h₄⟩ := hL i c (right_ne_zero_of_mul hi)
  constructor <;> omega

variable [DecidableEq n]

omit [Fintype n] in
theorem one_mem_shift : (1 : Matrix n n ℝ) ∈ shift obj grade 0 0 := by
  intro r c h
  have he : r = c := by
    by_contra hne
    exact h (Matrix.one_apply_ne hne)
  simp [he]

/-- The ordered product has the sum of the input shifts, also at length zero. -/
theorem orderedProduct_mem_shift {E : Type*} {x : E} {a b : Fin N → ℤ}
    {f : Fin N → E → Matrix n n ℝ} (h : ∀ i, f i x ∈ shift obj grade (a i) (b i)) :
    orderedProduct f x ∈ shift obj grade (∑ i, a i) (∑ i, b i) := by
  induction N with
  | zero =>
    simpa [orderedProduct] using (one_mem_shift (obj := obj) (grade := grade))
  | succ N ih =>
    rw [Fin.sum_univ_succ a, Fin.sum_univ_succ b]
    simp only [orderedProduct, List.ofFn_succ, List.prod_cons]
    exact mul_mem_shift (h 0) (ih (fun i => h i.succ))

end GlobalResolutions.Kernel.Twist.Grading
