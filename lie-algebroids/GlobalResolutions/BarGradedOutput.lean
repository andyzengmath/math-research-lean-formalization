module

public import GlobalResolutions.BarTargetCochain
public import GlobalResolutions.BarObjectCochain

@[expose] public section

/-!
# Curvature and the Hom differential in graded convolution

Use the identity of the indicated object at each end. The other cuts
give the products of the two contiguous Taylor cochains. These are
identifications of the target expression before imposing flatness or
the finite integral identities.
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
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {x : E}

namespace FramedAt

/-- Arity zero in a possibly larger ambient direct sum. -/
theorem targetCochain_curvature {path : Fin (0 + 1) → Fin (l + 1)}
    {m : Fin 0 → ℤ} {f : Input 0 → Forms E (Matrix n n ℝ) p}
    (h : FramedAt obj grade path m f x) :
    letI := matrixCoeff ℝ grade
    let r := objectCochain obj path f x 0
    targetCochain m f x = Raw.differential r + r * r := by
  let _ := matrixCoeff ℝ grade
  have ha : faceSeries m f x ∈ Raw.grade _ (Matrix n n ℝ) 1 := by
    simpa [outputDegree] using h.faceSeries_grade
  have hb : ∀ (q : ℕ) σ, (faceSeries m f x).val q σ ∈ matrixBlock obj (path 0) (path 0) :=
    h.faceSeries_block
  dsimp only [objectCochain]
  rw [objectFaceSeries_zero m, add_projectorEdge_curvature grade hb ha, targetCochain_object]
  exact congrArg (Raw.full _ + ·) (Raw.signedProduct_eq_mul ha _)

variable {path : Fin (k + 2) → Fin (l + 1)} {m : Fin (k + 1) → ℤ}
    {f : Input (k + 1) → Forms E (Matrix n n ℝ) p}
    (h : FramedAt obj grade path m f x)

include h

/-- The two endpoint cuts convert the full differential to equation (7.3). -/
theorem twistedTarget_eq :
    letI := matrixCoeff ℝ grade
    let r := objectCochain obj path f x
    let v := faceSeries m f x
    twistedTarget m f x =
      Raw.differential v + r (Fin.last _) * v - koszul (outputDegree m) • (v * r 0) := by
  let _ := matrixCoeff ℝ grade
  dsimp only [twistedTarget]
  rw [Raw.signedProduct_eq_mul (h.objectFaceSeries_grade (Fin.last _)),
    Raw.signedProduct_eq_mul h.faceSeries_grade]
  exact full_twisted_matrixBlock grade h.faceSeries_block _ _ h.faceSeries_grade

/-- All terms in the normalized output in positive arity. -/
theorem targetCochain_differential :
    letI := matrixCoeff ℝ grade
    let r := objectCochain obj path f x
    let v := faceSeries m f x
    targetCochain m f x =
      Raw.differential v + r (Fin.last _) * v - koszul (outputDegree m) • (v * r 0) +
        ∑ i : Fin k, koszul (cutExponent m i.succ.castSucc) •
          (frontSeries m f x i.succ.castSucc * backSeries m f x i.succ.castSucc) := by
  let _ := matrixCoeff ℝ grade
  rw [targetCochain_positive, h.twistedTarget_eq]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => h.taylorProduct_eq_mul i.succ.castSucc)

end FramedAt

end GlobalResolutions.Kernel.Bar
