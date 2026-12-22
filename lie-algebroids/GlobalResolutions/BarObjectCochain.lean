module

public import GlobalResolutions.BarFramedInputs
public import GlobalResolutions.BarMatrixCoeffEdge

@[expose] public section

/-!
# Object and mixed cochains in a common direct sum

The identity on an edge is the projection onto the individual
summand of the frame. For a morphism word the two projections
may differ. The graded product is the convolution of Section 7.
-/

open CategoryTheory
open scoped Simplicial
open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Kernel.Twist.Grading
open GlobalResolutions.Raw (matrixCoeff Cochain)
open scoped Matrix.Norms.Operator

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {p q k l : ℕ} {n E : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {path : Fin (k + 1) → Fin (l + 1)}
    {m : Fin k → ℤ} {f : Input k → Forms E (Matrix n n ℝ) p} {x : E}

/-- Add the identity of one object to its nonempty insertion series. -/
def objectCochain (obj : n → Fin (l + 1)) (path : Fin (k + 1) → Fin (l + 1))
    (f : Input k → Forms E (Matrix n n ℝ) p) (x : E) (a : Fin (k + 1)) :
    Cochain (Δ[p] : SSet.{0}) (Matrix n n ℝ) :=
  projectorEdge _ obj (path a) + objectFaceSeries f x a

theorem objectCochain_apply (obj : n → Fin (l + 1)) (path : Fin (k + 1) → Fin (l + 1))
    (f : Input k → Forms E (Matrix n n ℝ) p) (x : E) (a : Fin (k + 1))
    (e : Face p q) :
    (objectCochain obj path f x a).val q e.simplex =
      (if q = 1 then projector obj (path a) else 0) +
        series (Fin.elim0 : Fin 0 → ℤ) (fun _ => e.pull (f (.inl a))) x := by
  rw [objectCochain, Raw.Cochain.add_val, objectFaceSeries, faceSeries_apply]
  rfl

namespace FramedAt

variable (h : FramedAt obj grade path m f x)

include h

theorem objectFaceSeries_grade (a : Fin (k + 1)) :
    letI := matrixCoeff ℝ grade
    objectFaceSeries f x a ∈ Raw.grade _ (Matrix n n ℝ) 1 := by
  let _ := matrixCoeff ℝ grade
  have hv := (h.object a).faceSeries_grade
  simpa only [objectFaceSeries, outputDegree, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero] using hv

theorem objectCochain_grade (a : Fin (k + 1)) :
    letI := matrixCoeff ℝ grade
    objectCochain obj path f x a ∈ Raw.grade _ (Matrix n n ℝ) 1 := by
  let _ := matrixCoeff ℝ grade
  refine AddSubgroup.add_mem _ ?_ (h.objectFaceSeries_grade a)
  intro q σ
  simp only [projectorEdge]
  split
  · rename_i he
    subst q
    rw [Nat.cast_one, sub_self]
    exact mem_matrixCoeff_of_shift (projector_mem_shift obj grade _)
  · exact AddSubgroup.zero_mem _

theorem objectCochain_block (a : Fin (k + 1)) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    (objectCochain obj path f x a).val q σ ∈ matrixBlock obj (path a) (path a) := by
  rw [objectCochain, Raw.Cochain.add_val]
  refine Submodule.add_mem _ ?_ ((h.object a).faceSeries_block q σ)
  simp only [projectorEdge]
  split
  · exact projector_mem_matrixBlock _ _
  · exact Submodule.zero_mem _

theorem taylorProduct_eq_mul (a : Fin (k + 1)) :
    letI := matrixCoeff ℝ grade
    taylorProduct m f x a =
      koszul (cutExponent m a) • (frontSeries m f x a * backSeries m f x a) := by
  let _ := matrixCoeff ℝ grade
  exact congrArg (koszul (cutExponent m a) • ·)
    (Raw.signedProduct_eq_mul (h.front a).faceSeries_grade (backSeries m f x a))

end FramedAt

end GlobalResolutions.Kernel.Bar
