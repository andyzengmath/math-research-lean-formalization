module

public import GlobalResolutions.InsertedWords
public import GlobalResolutions.BarObjectUnit

@[expose] public section

/-!
# The framed object and Taylor equations in all dimensions

All inputs are homogeneous in a common graded frame. Only the structure
forms at the objects must be flat. The path can repeat objects.
-/

open CategoryTheory
open scoped Simplicial Matrix.Norms.Operator
open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Raw (matrixCoeff)

noncomputable section

namespace GlobalResolutions.Kernel.Bar.FramedAt

variable {p k l : ℕ} {n E : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} {x : E}

section Objects

variable {path : Fin (k + 1) → Fin (l + 1)} {m : Fin k → ℤ}
    {f : Input k → Forms E (Matrix n n ℝ) p} (h : FramedAt obj grade path m f x)
    (hf : ∀ i, SmoothForms P (f i)) (hP : UniqueDiffOn ℝ P) (hx : x ∈ P) (hflat : FlatAt f x)

include h hf hP hx hflat

/-- Include the summand projector on every edge of the object cochain. -/
theorem object_mc_of_flat (a : Fin (k + 1)) :
    letI := matrixCoeff ℝ grade
    let r := objectCochain obj path f x a
    Raw.differential r + r * r = 0 :=
  h.object_mc hf hP hx hflat a (faceWordIdentities _ _ (fun _ => hf (.inl a)) hx)

/-- The object in the algebra of cochains on the representable simplex. -/
def flatTwisting (a : Fin (k + 1)) :
    letI := matrixCoeff ℝ grade
    TwistedPrism.Twisting (Raw.algebra (Δ[p] : SSet.{0}) (Matrix n n ℝ)) :=
  h.twisting hf hP hx hflat a (faceWordIdentities _ _ (fun _ => hf (.inl a)) hx)

/-- The vertex unit is closed for the twisting attached to this object. -/
theorem taylor_identity_closed_of_flat (a : Fin (k + 1)) :
    letI := matrixCoeff ℝ grade
    let w := h.flatTwisting hf hP hx hflat a
    (Raw.algebra (Δ[p] : SSet.{0}) (Matrix n n ℝ)).D w w 0
      (faceSeries 0 (unaryConstant (f (.inl a)) (projector obj (path a))) x) = 0 :=
  h.taylor_identity_closed hf hP hx hflat a (faceWordIdentities _ _ (fun _ => hf (.inl a)) hx)

end Objects

variable {path : Fin (k + 2) → Fin (l + 1)} {m : Fin (k + 1) → ℤ}
    {f : Input (k + 1) → Forms E (Matrix n n ℝ) p} (h : FramedAt obj grade path m f x)
    (hf : ∀ i, SmoothForms P (f i)) (hP : UniqueDiffOn ℝ P) (hx : x ∈ P) (hflat : FlatAt f x)

include h hf hP hx hflat

/-- Positive arity with the source and target actions written separately. -/
theorem taylor_equation_of_flat :
    letI := matrixCoeff ℝ grade
    let r := objectCochain obj path f x
    let v := faceSeries m f x
    Raw.differential v + r (Fin.last _) * v - koszul (outputDegree m) • (v * r 0) +
        (∑ i : Fin k, koszul (cutExponent m i.succ.castSucc) •
          (frontSeries m f x i.succ.castSucc * backSeries m f x i.succ.castSucc)) =
      homCochain m f x + compositionCochain m f x :=
  h.taylor_equation hf hP hx hflat (faceWordIdentities m f hf hx)

/-- The same equation with the Hom differential of the two framed objects. -/
theorem taylor_equation_D_of_flat :
    letI := matrixCoeff ℝ grade
    let C := Raw.algebra (Δ[p] : SSet.{0}) (Matrix n n ℝ)
    let V := h.flatTwisting hf hP hx hflat
    C.D (V (Fin.last _)) (V 0) (outputDegree m) (faceSeries m f x) +
        (∑ i : Fin k, koszul (cutExponent m i.succ.castSucc) •
          (frontSeries m f x i.succ.castSucc * backSeries m f x i.succ.castSucc)) =
      homCochain m f x + compositionCochain m f x :=
  h.taylor_equation_D hf hP hx hflat (faceWordIdentities m f hf hx)
    (fun a => faceWordIdentities _ _ (fun _ => hf (.inl a)) hx)

end GlobalResolutions.Kernel.Bar.FramedAt
