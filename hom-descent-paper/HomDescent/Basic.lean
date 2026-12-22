module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Complex.Basic

/-!
# Total cochain spaces

The spaces in the paper carry a total norm at each finite level and the coordinate
topology at infinity. The formulas only use the closed homogeneous subspaces.
-/

@[expose] public section

noncomputable section
namespace HomDescent

variable {E F : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

/-- A total differential with specified closed homogeneous pieces. -/
structure Cochain (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] where
  grade : ℤ → Submodule ℂ E
  closed : ∀ i, IsClosed (grade i : Set E)
  d : E →L[ℂ] E
  square : ∀ x, d (d x) = 0
  d_grade : ∀ i x, x ∈ grade i → d x ∈ grade (i + 1)

/-- The degree shift concerns the cochain grading, independently of the Banach level. -/
def HasDegree (A : Cochain E) (B : Cochain F) (f : E → F) (k : ℤ) : Prop :=
  ∀ i x, x ∈ A.grade i → f x ∈ B.grade (i + k)

/-- A comparison with a continuous inverse up to two explicit chain homotopies. -/
structure Comparison (A : Cochain E) (B : Cochain F) (p : E →L[ℂ] F) where
  inv : F →L[ℂ] E
  left : E →L[ℂ] E
  right : F →L[ℂ] F
  proj_degree : HasDegree A B p 0
  inv_degree : HasDegree B A inv 0
  left_degree : HasDegree A A left (-1)
  right_degree : HasDegree B B right (-1)
  proj_chain : ∀ x, B.d (p x) = p (A.d x)
  inv_chain : ∀ y, A.d (inv y) = inv (B.d y)
  left_homotopy : ∀ x, x - inv (p x) = A.d (left x) + left (A.d x)
  right_homotopy : ∀ y, y - p (inv y) = B.d (right y) + right (B.d y)

end HomDescent
