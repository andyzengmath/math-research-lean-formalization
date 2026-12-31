module

public import GlobalResolutions.FrameExtension

@[expose] public section

/-!
# Frames of images of varying idempotents
-/

open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

variable {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype n] {d : ℕ}

/-- The columns give a smooth basis of the image of P. The rows
recover the coefficients in that basis. -/
def FrameOn (S : Set E) (P : E → Matrix n n ℝ) (C : E → Matrix n (Fin d) ℝ)
    (D : E → Matrix (Fin d) n ℝ) : Prop :=
  Extends S C ∧ Extends S D ∧ ∀ z ∈ S, C z * D z = P z ∧ D z * C z = 1

theorem FrameOn.mono {S T : Set E} {P : E → Matrix n n ℝ} {C : E → Matrix n (Fin d) ℝ}
    {D : E → Matrix (Fin d) n ℝ} (h : FrameOn S P C D) (ht : T ⊆ S) :
    FrameOn T P C D :=
  ⟨h.1.mono ht, h.2.1.mono ht, fun _ hz => h.2.2 _ (ht hz)⟩

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
