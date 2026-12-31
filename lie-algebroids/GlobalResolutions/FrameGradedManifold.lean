module

public import GlobalResolutions.FrameGradedSplit
public import GlobalResolutions.FrameGradedForms
public import GlobalResolutions.FrameManifold

@[expose] public section

/-!
# Frames of evaluated graded projective coefficients
-/

open Set
open scoped Matrix.Norms.Operator Manifold ContDiff

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

open GradedIndex

variable {E F H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {I : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N]
    {p k : ℕ} {G : Type*} [Fintype G] [DecidableEq G]

/-- A finite list of graded coefficients over the smooth functions admits a common
matrix representation on a parameter neighborhood times the entire simplex. -/
theorem smooth_graded_frames (M : Fin (k + 1) → G → Type*)
    [∀ j g, AddCommGroup (M j g)] [∀ j g, Module C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯ (M j g)]
    [∀ j g, Module.Finite C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯ (M j g)]
    [∀ j g, Module.Projective C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯ (M j g)]
    {S : Set E} {σ : E × Times p → N}
    (hσ : ∀ z ∈ S ×ˢ ordered p, ∃ (W : Set (E × Times p)) (f : E × Times p → N),
      IsOpen W ∧ z ∈ W ∧ ContMDiffOn 𝓘(ℝ, E × Times p) I ∞ f W ∧
      EqOn σ f ((S ×ˢ ordered p) ∩ W))
    {x : E} (hx : x ∈ S) :
    let ev := fun z => ContMDiffMap.evalRingHom (I := I) (I' := 𝓘(ℝ, ℝ))
      (n := ∞) (R := ℝ) (σ z)
    ∃ (Q : GradedSplit C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯ M) (U : Set E), IsOpen U ∧ x ∈ U ∧
      ∃ d, ∃ B : GradedFrame ((S ∩ U) ×ˢ ordered p) (Q.evaluated ev) d,
        (∀ j, SmoothForms (S ∩ U) (asForm (gradedProjection (Q.evaluated ev) d j)) ∧
          SmoothForms (S ∩ U) (asForm (B.columns j)) ∧ SmoothForms (S ∩ U) (asForm (B.rows j))) ∧
        ∀ (δ : G → ℤ) y, y ∈ S ∩ U →
          FrameChange.BlockFunction (obj Q.n d) (grade Q.n d δ) freeLabel freeLabel
            (fun j => asForm (gradedProjection (Q.evaluated ev) d j)) y ∧
          FrameChange.ImageFrame (obj Q.n d) (grade Q.n d δ) freeLabel frameLabel
            (fun j => asForm (gradedProjection (Q.evaluated ev) d j))
            (fun j => asForm (B.columns j)) (fun j => asForm (B.rows j)) y := by
  obtain ⟨Q⟩ := GradedSplit.exists_split C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯ M
  obtain ⟨U, ho, hm, d, ⟨B⟩⟩ := Q.local_frames (extends_evaluation hσ) hx
  exact ⟨Q, U, ho, hm, d, B, fun j => ⟨B.smooth_projection j, B.smooth_columns j, B.smooth_rows j⟩,
    fun δ _ hy => ⟨B.projection_function δ hy, B.imageFrame δ hy⟩⟩

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
