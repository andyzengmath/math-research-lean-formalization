module

public import GlobalResolutions.CEMixedInputs

@[expose] public section

/-!
# Real multilinear operations on the original homological grading
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

/-- The underlying list of homological degrees before suspension. -/
def slotDegrees {E : ℕ → Type*} (w : List (Σ i, E i)) : List ℤ :=
  w.map fun x => (x.1 : ℤ)

/-- A homogeneous test tuple in the direct sum. -/
def slotInputs (w : List (Σ i, G i)) : List (⨁ i, G i) :=
  w.map fun x => DirectSum.of G x.1 x.2

omit [∀ i, AddCommGroup (G i)] in
theorem inputWeight_slots (w : List (Σ i, G i)) :
    inputWeight w = (slotDegrees w).sum + w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [inputWeight, slotDegrees, List.map_cons, List.sum_cons, degree, List.length_cons,
      Nat.cast_succ] at *
    omega

/-- One operation in each arity on the whole direct sum, linear in each place. -/
structure MultilinearLaw (l : List (⨁ i, G i) → ⨁ i, G i) : Prop where
  add : ∀ (v w : List (⨁ i, G i)) (x y : ⨁ i, G i),
    l (v ++ (x + y) :: w) = l (v ++ x :: w) + l (v ++ y :: w)
  smul : ∀ (v w : List (⨁ i, G i)) (a : ℝ) (x : ⨁ i, G i),
    l (v ++ (a • x) :: w) = a • l (v ++ x :: w)

/-- The operations have positive arity, graded antisymmetry and degree n−2.
The unary operation is included. There is no Jacobi condition here. -/
structure BracketLaw (l : List (⨁ i, G i) → ⨁ i, G i) : Prop extends MultilinearLaw G l where
  empty : l [] = 0
  swap : ∀ (v w : List (⨁ i, G i)) i j (x : G i) (y : G j),
    l (v ++ DirectSum.of G i x :: DirectSum.of G j y :: w) =
      -koszul ((i : ℤ) * j) • l (v ++ DirectSum.of G j y :: DirectSum.of G i x :: w)
  slot : ∀ (w : List (Σ i, G i)) (i : ℕ), (i : ℤ) ≠ (slotDegrees w).sum + w.length - 2 →
    l (slotInputs G w) i = 0

variable {G} {l : List (⨁ i, G i) → ⨁ i, G i}

theorem MultilinearLaw.zsmul (h : MultilinearLaw G l)
    (v w : List (⨁ i, G i)) (a : ℤ) (x : ⨁ i, G i) :
    l (v ++ (a • x) :: w) = a • l (v ++ x :: w) := by
  simpa only [Int.cast_smul_eq_zsmul] using h.smul v w a x

theorem MultilinearLaw.zero (h : MultilinearLaw G l) (v w : List (⨁ i, G i)) :
    l (v ++ 0 :: w) = 0 := by
  simpa only [zero_smul] using h.smul v w 0 0

end GlobalResolutions.Kernel.CE
