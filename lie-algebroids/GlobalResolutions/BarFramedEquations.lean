module

public import GlobalResolutions.BarCochainEquation
public import GlobalResolutions.BarGradedOutput

@[expose] public section

/-!
# The framed object and Taylor equations

The argument is on one family of inputs over a closed simplex and all
of its faces. It converts the remaining hypotheses on individual finite
words into cochain identities with the prescribed degrees, matrix order,
and separate source and target identity edges.
-/

open CategoryTheory
open scoped Simplicial
open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Kernel.Twist.Grading
open GlobalResolutions.Raw (matrixCoeff Cochain)
open scoped Matrix.Norms.Operator

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {p k l : ℕ} {n E : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} {x : E}

namespace FramedAt

section Objects

variable {path : Fin (k + 1) → Fin (l + 1)} {m : Fin k → ℤ}
    {f : Input k → Forms E (Matrix n n ℝ) p} (h : FramedAt obj grade path m f x)
    (hf : ∀ i, SmoothForms P (f i)) (hP : UniqueDiffOn ℝ P) (hx : x ∈ P) (hflat : FlatAt f x)

include h hf hP hx hflat

/-- The curvature at a single summand vanishes when the individual
object words satisfy the finite identities on the faces. -/
theorem object_mc (a : Fin (k + 1))
    (hw : FaceWordIdentities (Fin.elim0 : Fin 0 → ℤ) (fun _ => f (.inl a)) x) :
    letI := matrixCoeff ℝ grade
    let r := objectCochain obj path f x a
    Raw.differential r + r * r = 0 := by
  let _ := matrixCoeff ℝ grade
  have hz : FlatAt (k := 0) (fun _ => f (.inl a)) x := fun _ => hflat a
  have hc := (h.object a).targetCochain_curvature
  have hi := cochain_equation (Fin.elim0 : Fin 0 → ℤ) (fun _ => f (.inl a))
    (fun _ => hf (.inl a)) hP hx hz hw
  rw [hc] at hi
  refine hi.trans ?_
  unfold homCochain compositionCochain
  rw [Finset.sum_eq_zero (fun i _ => Fin.elim0 i), Finset.sum_eq_zero (fun i _ => Fin.elim0 i),
    add_zero]

/-- The homogeneous Maurer–Cartan cochain in the common framed algebra. -/
def twisting (a : Fin (k + 1))
    (hw : FaceWordIdentities (Fin.elim0 : Fin 0 → ℤ) (fun _ => f (.inl a)) x) :
    letI := matrixCoeff ℝ grade
    TwistedPrism.Twisting (Raw.algebra (Δ[p] : SSet.{0}) (Matrix n n ℝ)) := by
  let _ := matrixCoeff ℝ grade
  exact ⟨objectCochain obj path f x a, h.objectCochain_grade a, h.object_mc hf hP hx hflat a hw⟩

end Objects

variable {path : Fin (k + 2) → Fin (l + 1)} {m : Fin (k + 1) → ℤ}
    {f : Input (k + 1) → Forms E (Matrix n n ℝ) p} (h : FramedAt obj grade path m f x)
    (hf : ∀ i, SmoothForms P (f i)) (hP : UniqueDiffOn ℝ P) (hx : x ∈ P)
    (hflat : FlatAt f x) (hw : FaceWordIdentities m f x)

include h hf hP hx hflat hw

/-- Positive arity, keeping the Hom differential explicit. The two
endpoint cuts are already included in the three terms on the first line. -/
theorem taylor_equation :
    letI := matrixCoeff ℝ grade
    let r := objectCochain obj path f x
    let v := faceSeries m f x
    Raw.differential v + r (Fin.last _) * v - koszul (outputDegree m) • (v * r 0) +
        (∑ i : Fin k, koszul (cutExponent m i.succ.castSucc) •
          (frontSeries m f x i.succ.castSucc * backSeries m f x i.succ.castSucc)) =
      homCochain m f x + compositionCochain m f x :=
  h.targetCochain_differential.symm.trans (cochain_equation m f hf hP hx hflat hw)

/-- When the endpoint objects also satisfy their finite word hypotheses,
the first three terms are the differential of the actual framed Hom complex. -/
theorem taylor_equation_D
    (ho : ∀ a : Fin (k + 2),
      FaceWordIdentities (Fin.elim0 : Fin 0 → ℤ) (fun _ => f (.inl a)) x) :
    letI := matrixCoeff ℝ grade
    let C := Raw.algebra (Δ[p] : SSet.{0}) (Matrix n n ℝ)
    let V := fun a => h.twisting hf hP hx hflat a (ho a)
    C.D (V (Fin.last _)) (V 0) (outputDegree m) (faceSeries m f x) +
        (∑ i : Fin k, koszul (cutExponent m i.succ.castSucc) •
          (frontSeries m f x i.succ.castSucc * backSeries m f x i.succ.castSucc)) =
      homCochain m f x + compositionCochain m f x :=
  h.taylor_equation hf hP hx hflat hw

end FramedAt

end GlobalResolutions.Kernel.Bar
