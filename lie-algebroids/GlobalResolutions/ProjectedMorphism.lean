module

public import GlobalResolutions.ProjectedDifferential

@[expose] public section

/-!
# Right-linear maps on projected matrix columns
-/

open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p l : ℕ} {E n : Type*} [Fintype n] [DecidableEq n]

/-- A homogeneous right-linear map from the projection Q to the projection P.
The map acts on all smooth fixed matrices modulo agreement on the closed
simplex. In the right-linearity test the first factor is homogeneous, and the
right factor is arbitrary and smooth. After applying the map, the left degree
in the product increases by m. -/
structure Morphism (obj : n → Fin (l + 1)) (grade : n → ℤ)
    (a b : Fin (l + 1)) (m : ℤ) (x : E) (P Q : Forms E (Matrix n n ℝ) p)
    (Φ : Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p) : Prop where
  congr : ∀ {U V}, SmoothSliceAt U x → Fixed x Q U → EqOnSlice x U V → EqOnSlice x (Φ U) (Φ V)
  maps : ∀ {U}, SmoothSliceAt U x → Fixed x Q U → SmoothSliceAt (Φ U) x ∧ Fixed x P (Φ U)
  degree : ∀ {U c r}, SmoothSliceAt U x → Fixed x Q U → FramedSlot obj grade b c r U x →
    FramedSlot obj grade a c (m + r) (Φ U) x
  linear : ∀ {U V c r}, SmoothSliceAt U x → Fixed x Q U → FramedSlot obj grade b c r U x →
    SmoothSliceAt V x → EqOnSlice x (Φ (product r U V)) (product (m + r) (Φ U) V)

end GlobalResolutions.Kernel.Bar.Projected
