module

public import GlobalResolutions.ImageFrame
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# Linear maps on the endpoint images

Apply the rows at the source and the columns at the target.
The intermediate coordinate projector cancels for composable blocks.
-/

open scoped Matrix.Norms.Operator

noncomputable section

namespace GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame

variable {p k l : ℕ} {n E : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {x : E}
    {path coord : Fin (k + 1) → Fin (l + 1)}
    {P C D : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    (F : ImageFrame obj grade path coord P C D x)

/-- Restrict the ambient matrix to a map between the two actual ranges. -/
def imageMap (a b : Fin (k + 1)) (s t : ordered p) (V : Matrix n n ℝ) :
    LinearMap.range (P b 0 (x, t.val) ![]).mulVecLin →ₗ[ℝ]
      LinearMap.range (P a 0 (x, s.val) ![]).mulVecLin :=
  (C a 0 (x, s.val) ![] * V * D b 0 (x, t.val) ![]).mulVecLin.restrict (by
    intro v _
    refine ⟨(C a 0 (x, s.val) ![] * V * D b 0 (x, t.val) ![]).mulVec v, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← mul_assoc, ← mul_assoc,
      F.image_columns a s.val s.property, Matrix.mulVecLin_apply])

theorem imageMap_apply (a b : Fin (k + 1)) (s t : ordered p) (V : Matrix n n ℝ)
    (v : LinearMap.range (P b 0 (x, t.val) ![]).mulVecLin) :
    (F.imageMap a b s t V v).val =
      (C a 0 (x, s.val) ![] * V * D b 0 (x, t.val) ![]).mulVec v.val :=
  rfl

/-- The coordinate projector induces the identity on the moving image. -/
theorem imageMap_id (a : Fin (k + 1)) (s : ordered p) :
    F.imageMap a a s s (projector obj (coord a)) = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨v, w, hw⟩
  apply Subtype.ext
  rw [imageMap_apply, mul_projector_of_mem_matrixBlock (F.columns.mem_block a s.val s.property),
    F.image a s.val s.property]
  change (P a 0 (x, s.val) ![]).mulVec v = v
  rw [← hw, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, F.image_idem a s.val s.property]

/-- A composable coordinate block cancels the intermediate rows and columns. -/
theorem imageMap_comp (a b c : Fin (k + 1)) (s t u : ordered p) {V : Matrix n n ℝ}
    (hV : V ∈ matrixBlock obj (coord a) (coord b)) (W : Matrix n n ℝ) :
    (F.imageMap a b s t V).comp (F.imageMap b c t u W) = F.imageMap a c s u (V * W) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  rw [LinearMap.comp_apply, imageMap_apply, imageMap_apply, imageMap_apply, Matrix.mulVec_mulVec,
    ← mul_assoc, ← mul_assoc, mul_assoc _ (D b 0 (x, t.val) ![]),
    F.retract b t.val t.property, mul_assoc _ V, mul_projector_of_mem_matrixBlock hV,
    mul_assoc _ V W]

end GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame
