module

public import GlobalResolutions.ProjectedSourceCochains
public import GlobalResolutions.ProjectedWordOperations
public import GlobalResolutions.ProjectedCochainCongruence

@[expose] public section

/-!
# The two source cochains agree with the framed formulas
-/

open CategoryTheory GlobalResolutions.Kernel.Twist
open GlobalResolutions.Raw (Cochain matrixCoeff)
open scoped Matrix.Norms.Operator Simplicial

namespace GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt

open FrameChange

variable {p k l : ℕ} {E n : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {path coord : Fin (k + 1) → Fin (l + 1)}
    {m : Fin k → ℤ} {x : E}
    {P C B : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    {D : Fin (k + 1) → Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p}
    {Φ : Fin k → Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p}
    (h : MorphismWordAt obj grade path m P D Φ x) (F : ImageFrame obj grade path coord P C B x)

include h F

theorem hom_eq :
    homCochain m (coordinates D Φ C B) x = commutatorCochain m D Φ C B x := by
  unfold homCochain commutatorCochain
  refine Finset.sum_congr rfl fun i _ => ?_
  apply congrArg
  exact faceSeries_congr (replace_congr (h.hom F i).symm)

theorem composition_eq :
    compositionCochain m (coordinates D Φ C B) x = compositeCochain m D Φ C B x := by
  unfold compositionCochain compositeCochain
  refine Finset.sum_congr rfl fun a _ => ?_
  let i : Fin k := ⟨a.val + 1, by omega⟩
  let j : Fin k := ⟨a.val, by omega⟩
  have he : i.castSucc = j.succ := Fin.ext rfl
  dsimp only
  apply congrArg
  exact faceSeries_congr (replace_congr (h.composition F i j he).symm)

end GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt
