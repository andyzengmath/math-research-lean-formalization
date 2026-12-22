module

public import GlobalResolutions.BarMorphismSupport
public import GlobalResolutions.BarInputCochain
public import GlobalResolutions.BarChangedDegree

@[expose] public section

/-!
# The two source cochains in the graded frame

Each summand has the original endpoints. A Hom differential raises one
degree, and composition removes one suspension. Both contributions
therefore have degree one higher than the original Taylor cochain.
-/

open CategoryTheory
open scoped Simplicial
open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Raw (matrixCoeff Cochain)
open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar

variable {k l p : ℕ}

namespace Change

theorem outputDegree_dMap (m : Fin k → ℤ) (a : Fin k) :
    outputDegree ((dMap a).degrees m (m a + 1)) = outputDegree m + 1 := by
  have he : Operation.unary.degree m (dMap a) = m a + 1 := by
    change inputDegree m ((dMap a).operand 0) + 1 = _
    rw [dMap_operand]
    rfl
  rw [← he]
  exact Operation.unary.outputDegree_new m _

theorem outputDegree_mapPair (m : Fin (k + 2) → ℤ) (a : Fin (k + 1)) :
    outputDegree ((mapPair (k := k + 2) a).degrees m (m a.succ + m a.castSucc)) =
      outputDegree m + 1 := by
  let c := mapPair (k := k + 2) a
  have he : Operation.binary.degree m c = m a.succ + m a.castSucc := by
    change inputDegree m (c.operand 0) + inputDegree m (c.operand 1) = _
    rw [mapPair_operand_zero, mapPair_operand_one]
    rfl
  rw [← he]
  exact Operation.binary.outputDegree_new m _

end Change

namespace FramedAt

variable {n E : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {path : Fin (k + 1) → Fin (l + 1)}
    {m : Fin k → ℤ} {f : Input k → Forms E (Matrix n n ℝ) p} {x : E}
    (h : FramedAt obj grade path m f x)

include h

theorem compositionCochain_grade :
    letI := matrixCoeff ℝ grade
    compositionCochain m f x ∈ Raw.grade _ (Matrix n n ℝ) (outputDegree m + 1) := by
  let _ := matrixCoeff ℝ grade
  unfold compositionCochain
  refine AddSubgroup.sum_mem _ fun a _ => AddSubgroup.zsmul_mem _ ?_ _
  match k with
  | 0 => exact Fin.elim0 a
  | 1 => exact Fin.elim0 a
  | k + 2 =>
    rw [← Change.outputDegree_mapPair m a]
    exact (h.mapPair a).faceSeries_grade

theorem compositionCochain_block (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    (compositionCochain m f x).val q σ ∈ matrixBlock obj (path (Fin.last k)) (path 0) := by
  rw [compositionCochain, Cochain.sum_val]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [Cochain.smul_val]
  refine Submodule.smul_of_tower_mem _ _ ?_
  match k with
  | 0 => exact Fin.elim0 a
  | 1 => exact Fin.elim0 a
  | k + 2 =>
    have hb := (h.mapPair a).faceSeries_block q σ
    rw [Function.comp_apply, Function.comp_apply, Fin.succAbove_ne_last_last (by simp),
      Fin.succAbove_ne_zero_zero (by simp)] at hb
    exact hb

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    (hs : ∀ a, SmoothForms P (f (.inr a))) (hx : x ∈ P)

include hs hx

theorem homCochain_grade :
    letI := matrixCoeff ℝ grade
    homCochain m f x ∈ Raw.grade _ (Matrix n n ℝ) (outputDegree m + 1) := by
  let _ := matrixCoeff ℝ grade
  unfold homCochain
  refine AddSubgroup.sum_mem _ fun a _ => AddSubgroup.zsmul_mem _ ?_ _
  cases k with
  | zero => exact Fin.elim0 a
  | succ k =>
    rw [← Change.outputDegree_dMap m a]
    exact (h.dMap a (hs a) hx).faceSeries_grade

theorem homCochain_block (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    (homCochain m f x).val q σ ∈ matrixBlock obj (path (Fin.last k)) (path 0) := by
  rw [homCochain, Cochain.sum_val]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [Cochain.smul_val]
  refine Submodule.smul_of_tower_mem _ _ ?_
  cases k with
  | zero => exact Fin.elim0 a
  | succ k => exact (h.dMap a (hs a) hx).faceSeries_block q σ

end FramedAt

end GlobalResolutions.Kernel.Bar
