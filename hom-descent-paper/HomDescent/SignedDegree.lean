module

public import HomDescent.SignedAction
public import HomDescent.InsertGrade

/-!
# Form and cochain degrees of signed insertions

Both terms raise the form degree by `k`. The target connection shifts the
output fiber degree, while the source connection shifts the input fiber
degree before the block acts. Both raise the cochain degree by one.
-/

@[expose] public section

noncomputable section
namespace HomDescent.Component

universe ui us ux ua ub ud

variable {B : Blocks.{ui,us,ux}} {P : Factors B} {L : B.ModuleLevels}
  {G : Tower.Coordinates.{ua,ub,ud,ux} L.differential.tower} {R : G.Regularizer}
  {A : GeneratorCoordinates P L G R} {k : ℕ} (F : Component A k)

/-- The target term lands in the shifted output fiber. -/
theorem targetOp_piece (n : ℕ) (i : B.I) (u : B.Block n i) (b : G.B) :
    F.targetOp n i u b ∈ (G.tensor (n + k)).piece (fun a c ↦
      a ∈ G.formDegree (n + k) (B.form i + k : ℕ) ∧ c ∈ G.outputDegree (B.target i + 1 - k)) := by
  rw [F.targetOp_apply]
  refine (P.tensor n i).insert_piece (F.Q n) (G.tensor (n + k)) (F.left n i)
    ((F.target n).comp (A.targetIncl i)) _ _ (F.left_grade n i) ?_ (A.restrict n i u b)
  intro c
  exact F.target_grade n (B.target i) (A.targetIncl i c) (A.target_grade i c)

/-- The expanded block takes values in its original output fiber on every generator. -/
theorem sourceOp_piece (n : ℕ) (i : B.I) (u : B.Block n i) (b : G.B) :
    F.sourceOp n i u b ∈ (G.tensor (n + k)).piece (fun a c ↦
      a ∈ G.formDegree (n + k) (B.form i + k : ℕ) ∧ c ∈ G.outputDegree (B.target i)) := by
  rw [F.sourceOp_apply]
  refine (F.W n).insert_piece (A.expanded n i) (G.tensor (n + k)) (F.right n i)
    (A.expand n i u) _ _ (F.right_grade n i) ?_ (F.source n b)
  intro c
  rw [A.expand_apply]
  exact (P.tensor n i).right_piece (A.expanded n i) (A.targetIncl i)
    (G.outputDegree (B.target i)) (A.target_grade i) (A.restrict n i u c)

/-- Each column is supported in the prescribed output form degree. -/
theorem col_form (n : ℕ) (i : B.I) (u : B.Block n i) (j : B.I)
    (h : B.form j ≠ B.form i + k) : F.col n i u j = 0 := by
  refine A.form_support (n + k) (F.col n i u) (B.form i + k) ?_ j h
  intro b
  rw [F.op_col]
  apply Submodule.sub_mem
  · apply Submodule.smul_mem
    refine (G.tensor (n + k)).piece_mono _ _ ?_ (F.targetOp_piece n i u b)
    exact fun _ _ hmem ↦ hmem.1
  · apply Submodule.smul_mem
    refine (G.tensor (n + k)).piece_mono _ _ ?_ (F.sourceOp_piece n i u b)
    exact fun _ _ hmem ↦ hmem.1

private theorem restrict_zero (n : ℕ) (i : B.I) (u : B.Block n i) {d : ℤ} {b : G.B}
    (hb : b ∈ G.inputDegree d) (h : B.source i ≠ d) : A.restrict n i u b = 0 := by
  rw [A.restrict_apply, A.source_grade i d b hb h, ContinuousLinearMap.map_zero,
    ContinuousLinearEquiv.map_zero]

private theorem sourceOp_zero (n : ℕ) (i : B.I) (u : B.Block n i) {d : ℤ} {b : G.B}
    (hb : b ∈ G.inputDegree d) (h : B.source i ≠ d + 1 - k) : F.sourceOp n i u b = 0 := by
  rw [F.sourceOp_apply]
  refine (F.W n).insert_zero_of (A.expanded n i) (G.tensor (n + k)) (F.right n i)
    (A.expand n i u) (G.inputDegree (d + 1 - k)) ?_ (F.source n b) (F.source_grade n d b hb)
  intro c hc
  rw [A.expand_apply, restrict_zero (A := A) n i u hc h, ContinuousLinearMap.map_zero]

/-- The source and target terms both raise the total cochain degree by one. -/
theorem col_degree (n : ℕ) (i : B.I) (u : B.Block n i) :
    F.col n i u ∈ B.grade (n + k) (B.degree i + 1) := by
  change F.col n i u ∈ (L.differential.tower.C (n + k)).grade (B.degree i + 1)
  apply (G.grade (n + k) (B.degree i + 1) (F.col n i u)).mpr
  intro d b hb
  change blocksOp L G (n + k) (F.col n i u) b ∈ (G.tensor (n + k)).piece (fun a c ↦
    ∃ q h, a ∈ G.formDegree (n + k) q ∧ c ∈ G.outputDegree h ∧ q + h = d + (B.degree i + 1))
  rw [F.op_col]
  apply Submodule.sub_mem
  · apply Submodule.smul_mem
    by_cases h : B.source i = d
    · refine (G.tensor (n + k)).piece_mono _ _ ?_ (F.targetOp_piece n i u b)
      intro a c hac
      refine ⟨(B.form i + k : ℕ), B.target i + 1 - k, hac.1, hac.2, ?_⟩
      unfold Blocks.degree
      omega
    · rw [F.targetOp_apply, restrict_zero (A := A) n i u hb h, ContinuousLinearMap.map_zero]
      exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    by_cases h : B.source i = d + 1 - k
    · refine (G.tensor (n + k)).piece_mono _ _ ?_ (F.sourceOp_piece n i u b)
      intro a c hac
      refine ⟨(B.form i + k : ℕ), B.target i, hac.1, hac.2, ?_⟩
      unfold Blocks.degree
      omega
    · rw [F.sourceOp_zero n i u hb h]
      exact Submodule.zero_mem _

end HomDescent.Component
