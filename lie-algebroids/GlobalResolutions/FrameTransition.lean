module

public import GlobalResolutions.FrameImage

@[expose] public section

/-!
# Smooth transitions between frames of the same image

The transition from frame j to frame i applies the columns of j followed
by the rows of i. Each frame keeps its own coordinate index.
-/

open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame.FrameOn

variable {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype n]
    {S : Set E} {P : E → Matrix n n ℝ} {a b c : ℕ}
    {C₁ : E → Matrix n (Fin a) ℝ} {D₁ : E → Matrix (Fin a) n ℝ}
    {C₂ : E → Matrix n (Fin b) ℝ} {D₂ : E → Matrix (Fin b) n ℝ}
    (hi : FrameOn S P C₁ D₁) (hj : FrameOn S P C₂ D₂)
    {z : E}

include hi in
theorem transition_self (hz : z ∈ S) : D₁ z * C₁ z = 1 :=
  (hi.2.2 z hz).2

include hi hj

theorem transition_extends : Extends S (fun z => D₁ z * C₂ z) :=
  hi.2.1.matrix_mul hj.1

theorem columns_transition (hz : z ∈ S) : C₁ z * (D₁ z * C₂ z) = C₂ z := by
  rw [← Matrix.mul_assoc, (hi.2.2 z hz).1, ← (hj.2.2 z hz).1,
    Matrix.mul_assoc, hj.transition_self hz, Matrix.mul_one]

theorem transition_rows (hz : z ∈ S) : D₁ z * C₂ z * D₂ z = D₁ z := by
  rw [Matrix.mul_assoc, (hj.2.2 z hz).1, ← (hi.2.2 z hz).1,
    ← Matrix.mul_assoc, hi.transition_self hz, Matrix.one_mul]

/-- The third columns may be arbitrary. Only the first two frame identities are used. -/
theorem transition_cocycle (C₃ : E → Matrix n (Fin c) ℝ) (hz : z ∈ S) :
    (D₁ z * C₂ z) * (D₂ z * C₃ z) = D₁ z * C₃ z := by
  rw [← Matrix.mul_assoc, hi.transition_rows hj hz]

theorem transition_inverse (hz : z ∈ S) :
    (D₁ z * C₂ z) * (D₂ z * C₁ z) = 1 ∧ (D₂ z * C₁ z) * (D₁ z * C₂ z) = 1 :=
  ⟨(hi.transition_cocycle hj C₁ hz).trans (hi.transition_self hz),
    (hj.transition_cocycle hi C₂ hz).trans (hj.transition_self hz)⟩

end GlobalResolutions.Kernel.Bar.ProjectiveFrame.FrameOn
