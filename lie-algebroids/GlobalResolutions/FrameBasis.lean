module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

/-!
# Splitting an idempotent at a base point

Coordinates in a basis of the image give a retraction to a finite
coordinate space. The image can have dimension zero.
-/

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

/-- Split an arbitrary real idempotent using a basis of its image. -/
theorem basis_split {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℝ}
    (h : P * P = P) :
    ∃ (d : ℕ) (i : Matrix n (Fin d) ℝ) (r : Matrix (Fin d) n ℝ), i * r = P ∧ r * i = 1 := by
  let T := P.mulVecLin
  have hT : LinearMap.IsProj T.range T := by
    apply (LinearMap.isProj_range_iff_isIdempotentElem T).mpr
    change P.mulVecLin.comp P.mulVecLin = P.mulVecLin
    rw [← Matrix.mulVecLin_mul, h]
  let e := (Module.finBasis ℝ T.range).equivFun
  let i := T.range.subtype.comp e.symm.toLinearMap
  let r := e.toLinearMap.comp hT.codRestrict
  have hir : i.comp r = T := by
    apply LinearMap.ext
    intro v
    change ↑(e.symm (e (hT.codRestrict v))) = T v
    rw [e.symm_apply_apply, hT.codRestrict_apply]
  have hri : r.comp i = LinearMap.id := by
    apply LinearMap.ext
    intro v
    change e (hT.codRestrict ↑(e.symm v)) = v
    rw [hT.codRestrict_apply_cod, e.apply_symm_apply]
  refine ⟨Module.finrank ℝ T.range, LinearMap.toMatrix' i, LinearMap.toMatrix' r, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hir]
    exact Matrix.toMatrix'_mulVecLin P
  · rw [← LinearMap.toMatrix'_comp, hri, LinearMap.toMatrix'_id]

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
