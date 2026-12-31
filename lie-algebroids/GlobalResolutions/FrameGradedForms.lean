module

public import GlobalResolutions.FrameGradedMatrix
public import GlobalResolutions.FrameZeroForm

@[expose] public section

/-!
# Smooth graded image frames on a whole simplex
-/

open Set
open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

open GradedIndex

namespace GradedFrame

variable {p k : ℕ} {G E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n d : Fin (k + 1) → G → ℕ} {S : Set E} {x : E}
    {P : ∀ j g, E × Times p → Matrix (Fin (n j g)) (Fin (n j g)) ℝ}
    [Fintype G] [DecidableEq G]
    (F : GradedFrame (S ×ˢ ordered p) P d)

theorem smooth_columns (j : Fin (k + 1)) : SmoothForms S (asForm (F.columns j)) :=
  smoothForms_asForm (F.extends_columns j)

theorem smooth_rows (j : Fin (k + 1)) : SmoothForms S (asForm (F.rows j)) :=
  smoothForms_asForm (F.extends_rows j)

include F in
theorem smooth_projection (j : Fin (k + 1)) : SmoothForms S (asForm (gradedProjection P d j)) :=
  smoothForms_asForm (F.extends_projection j)

include F in
theorem projection_function (δ : G → ℤ) (hx : x ∈ S) :
    FrameChange.BlockFunction (obj n d) (grade n d δ) freeLabel freeLabel
      (fun j => asForm (gradedProjection P d j)) x := by
  apply blockFunction_asForm F.extends_projection hx
  intro j z _ r c h
  obtain ⟨g, i, l, rfl, rfl, _⟩ := gradedBlock_support _ _ (fun g => P j g z) h
  exact ⟨rfl, rfl, sub_self (δ g)⟩

/-- On every slice the jointly smooth frames satisfy the image comparison hypotheses. -/
theorem imageFrame (δ : G → ℤ) (hx : x ∈ S) :
    FrameChange.ImageFrame (obj n d) (grade n d δ) freeLabel frameLabel
      (fun j => asForm (gradedProjection P d j))
      (fun j => asForm (F.columns j)) (fun j => asForm (F.rows j)) x := by
  refine ⟨blockFunction_asForm F.extends_columns hx ?_, blockFunction_asForm F.extends_rows hx ?_,
    fun j t ht => F.columns_rows j (z := (x, t)) ⟨hx, ht⟩,
    fun j t ht => F.rows_columns j (z := (x, t)) ⟨hx, ht⟩⟩
  · intro j z _ r c h
    obtain ⟨g, i, l, rfl, rfl, _⟩ := gradedBlock_support _ _ (fun g => F.C j g z) h
    exact ⟨rfl, rfl, sub_self (δ g)⟩
  · intro j z _ r c h
    obtain ⟨g, i, l, rfl, rfl, _⟩ := gradedBlock_support _ _ (fun g => F.D j g z) h
    exact ⟨rfl, rfl, sub_self (δ g)⟩

end GradedFrame

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
