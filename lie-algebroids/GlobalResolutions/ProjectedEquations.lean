module

public import GlobalResolutions.ProjectedSourceComparison
public import GlobalResolutions.BarFramedSlice

@[expose] public section

/-!
# Bar equations for right-linear maps in moving frames
-/

open CategoryTheory GlobalResolutions.Kernel.Twist
open GlobalResolutions.Raw (Cochain matrixCoeff)
open scoped Matrix.Norms.Operator Simplicial

namespace GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt

open FrameChange

variable {p k l : ℕ} {E n : Type*} [Fintype n] [DecidableEq n]

section Objects

variable {obj : n → Fin (l + 1)} {grade : n → ℤ} {path coord : Fin (k + 1) → Fin (l + 1)}
    {m : Fin k → ℤ} {x : E}
    {P C B : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    {D : Fin (k + 1) → Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p}
    {Φ : Fin k → Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p}
    (h : MorphismWordAt obj grade path m P D Φ x) (F : ImageFrame obj grade path coord P C B x)

include h F

/-- The cochain of each object satisfies the raw Maurer–Cartan equation. -/
theorem object_mc (a : Fin (k + 1)) :
    letI := matrixCoeff ℝ grade
    let r := objectCochain obj coord (coordinates D Φ C B) x a
    Raw.differential r + r * r = 0 :=
  (h.framed F).object_mc_slice (h.smooth F) (h.flat F) a

end Objects

variable {obj : n → Fin (l + 1)} {grade : n → ℤ} {path coord : Fin (k + 2) → Fin (l + 1)}
    {m : Fin (k + 1) → ℤ} {x : E}
    {P C B : Fin (k + 2) → Forms E (Matrix n n ℝ) p}
    {D : Fin (k + 2) → Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p}
    {Φ : Fin (k + 1) → Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p}
    (h : MorphismWordAt obj grade path m P D Φ x) (F : ImageFrame obj grade path coord P C B x)

include h F

/-- At every positive arity, the two terms on the right use the actual
commutator and composition of the projected maps. -/
theorem taylor_equation :
    letI := matrixCoeff ℝ grade
    let f := coordinates D Φ C B
    let r := objectCochain obj coord f x
    let v := faceSeries m f x
    Raw.differential v + r (Fin.last _) * v - koszul (outputDegree m) • (v * r 0) +
        (∑ i : Fin k, koszul (cutExponent m i.succ.castSucc) •
          (frontSeries m f x i.succ.castSucc * backSeries m f x i.succ.castSucc)) =
      commutatorCochain m D Φ C B x + compositeCochain m D Φ C B x :=
  ((h.framed F).taylor_equation_slice (h.smooth F) (h.flat F)).trans
    (congrArg₂ (· + ·) (h.hom_eq F) (h.composition_eq F))

end GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt
