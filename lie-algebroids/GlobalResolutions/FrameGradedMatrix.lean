module

public import GlobalResolutions.FrameGradedIndex
public import GlobalResolutions.FrameGradedBlock
public import GlobalResolutions.FrameFamily

@[expose] public section

/-!
# Assembling the projection, columns and rows
-/

open Set
open scoped Matrix.Norms.Operator

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

variable {k : ℕ} {G X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n d : Fin (k + 1) → G → ℕ} {T : Set X}
    {P : ∀ j g, X → Matrix (Fin (n j g)) (Fin (n j g)) ℝ}
    [Fintype G] [DecidableEq G]

open GradedIndex

/-- The free part of the common algebra carries the original projections. -/
def gradedProjection (P : ∀ j g, X → Matrix (Fin (n j g)) (Fin (n j g)) ℝ)
    (d : Fin (k + 1) → G → ℕ) (j : Fin (k + 1)) (z : X) :
    Matrix (GradedIndex n d) (GradedIndex n d) ℝ :=
  gradedBlock (free n d j) (free n d j) (fun g => P j g z)

namespace GradedFrame

variable (F : GradedFrame T P d)

def columns (j : Fin (k + 1)) (z : X) : Matrix (GradedIndex n d) (GradedIndex n d) ℝ :=
  gradedBlock (free n d j) (frame n d j) (fun g => F.C j g z)

def rows (j : Fin (k + 1)) (z : X) : Matrix (GradedIndex n d) (GradedIndex n d) ℝ :=
  gradedBlock (frame n d j) (free n d j) (fun g => F.D j g z)

theorem extends_columns (j : Fin (k + 1)) : Extends T (F.columns j) :=
  extends_gradedBlock _ _ (U := F.C j) (fun g => (F.pieces j g).1)

theorem extends_rows (j : Fin (k + 1)) : Extends T (F.rows j) :=
  extends_gradedBlock _ _ (U := F.D j) (fun g => (F.pieces j g).2.1)

theorem columns_rows (j : Fin (k + 1)) {z : X} (hz : z ∈ T) :
    F.columns j z * F.rows j z = gradedProjection P d j z := by
  rw [columns, rows, gradedBlock_mul, gradedProjection]
  exact congrArg (gradedBlock _ _) (funext fun g => ((F.pieces j g).2.2 z hz).1)

theorem rows_columns (j : Fin (k + 1)) {z : X} (hz : z ∈ T) :
    F.rows j z * F.columns j z = projector (obj n d) (frameLabel j) := by
  rw [rows, columns, gradedBlock_mul]
  have h : (fun g => F.D j g z * F.C j g z) = fun _ => 1 :=
    funext fun g => ((F.pieces j g).2.2 z hz).2
  rw [h, gradedBlock_one _ _ _ (obj_frame_iff n d j)]

include F in
theorem extends_projection (j : Fin (k + 1)) : Extends T (gradedProjection P d j) :=
  ((F.extends_columns j).matrix_mul (F.extends_rows j)).congr (fun _ hz => F.columns_rows j hz)

end GradedFrame

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
