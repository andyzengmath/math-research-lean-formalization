module

public import GlobalResolutions.ProjectedImage

@[expose] public section

/-!
# A relative operator on projected columns
-/

open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p l : ℕ} {E n : Type*} [Fintype n] [DecidableEq n]

/-- A degree-one differential on smooth projected matrix columns. We test the
right Leibniz rule on a homogeneous left matrix with any smooth right factor.
The function D represents the operator only on smooth fixed inputs modulo
equality on the slice. Its real linearity there follows from the action formula. -/
structure Operator (obj : n → Fin (l + 1)) (grade : n → ℤ) (a : Fin (l + 1))
    (x : E) (P : Forms E (Matrix n n ℝ) p)
    (D : Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p) : Prop where
  congr : ∀ {U V}, SmoothSliceAt U x → Fixed x P U → EqOnSlice x U V → EqOnSlice x (D U) (D V)
  maps : ∀ {U}, SmoothSliceAt U x → Fixed x P U → SmoothSliceAt (D U) x ∧ Fixed x P (D U)
  degree : ∀ {U b m}, SmoothSliceAt U x → Fixed x P U → FramedSlot obj grade a b m U x →
    FramedSlot obj grade a b (m + 1) (D U) x
  leibniz : ∀ {U V b m}, SmoothSliceAt U x → Fixed x P U → FramedSlot obj grade a b m U x →
    SmoothSliceAt V x → EqOnSlice x (D (product m U V))
      (product (m + 1) (D U) V + (-1 : ℝ) ^ m • product m U (differential V))
  square : ∀ {U}, SmoothSliceAt U x → Fixed x P U → EqOnSlice x (D (D U)) 0

end GlobalResolutions.Kernel.Bar.Projected
