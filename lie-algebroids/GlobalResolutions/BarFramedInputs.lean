module

public import GlobalResolutions.BarAlgebraOutput
public import GlobalResolutions.BarMatrixCoeffBlock

@[expose] public section

/-!
# Composable graded inputs in a single frame

A list of objects specifies the source and target of every input.
It need not be injective. This permits restriction to either part
of a cut, and in particular to the one object of an arity-zero word.
-/

open CategoryTheory
open scoped Simplicial
open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Kernel.Twist.Grading
open GlobalResolutions.Raw (matrixCoeff Cochain)
open scoped Matrix.Norms.Operator

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {p q k l : ℕ} {n E : Type*} [Fintype n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {path : Fin (k + 1) → Fin (l + 1)}
    {m : Fin k → ℤ} {f : Input k → Forms E (Matrix n n ℝ) p} {x : E}

/-- Each homogeneous matrix coefficient has the specified two endpoints
and internal degree on the closed simplex over the parameter x. -/
def FramedAt (obj : n → Fin (l + 1)) (grade : n → ℤ) (path : Fin (k + 1) → Fin (l + 1))
    (m : Fin k → ℤ) (f : Input k → Forms E (Matrix n n ℝ) p) (x : E) : Prop :=
  ∀ (i : Input k) (d : Fin (p + 1)) (z : Times p), z ∈ ordered p →
    ∀ (v : Fin d.val → Times p) (r c : n), f i d (x, z) v r c ≠ 0 →
      obj r = path (Sum.elim id Fin.succ i) ∧ obj c = path (Sum.elim id Fin.castSucc i) ∧
        grade r - grade c = inputDegree m i - d.val

/-- In the original direct sum this is the support condition for the Taylor series. -/
theorem framedAt_iff_inputSupport (obj : n → Fin (k + 1))
    (g : Input k → Forms E (Matrix n n ℝ) (p + 1)) :
    FramedAt obj grade id m g x ↔ InputSupport obj grade m g x := Iff.rfl

namespace FramedAt

variable (h : FramedAt obj grade path m f x)

include h

theorem pull (e : Face p q) :
    FramedAt obj grade path m (fun i => e.pull (f i)) x := by
  intro i d z hz v r c hrc
  exact h i (d.castLE (Nat.succ_le_succ e.dim_le)) _ (e.mapsTo_ordered hz)
    (fun j => e.linear (v j)) r c hrc

theorem object (a : Fin (k + 1)) :
    FramedAt obj grade (fun _ : Fin 1 => path a) (Fin.elim0 : Fin 0 → ℤ)
      (fun _ => f (.inl a)) x := by
  rintro (i | i)
  · exact h (.inl a)
  · exact Fin.elim0 i

/-- A substring of the morphisms, starting at object b. -/
theorem substring {j : ℕ} (b : ℕ) (hb : j + b ≤ k) :
    FramedAt obj grade (fun i : Fin (j + 1) => path ⟨i.val + b, by omega⟩)
      (fun i : Fin j => m ⟨i.val + b, by omega⟩) (fun i => f (shiftInput b hb i)) x := by
  rintro (i | i) d z hz v r c hrc
  · exact h _ _ _ hz v r c hrc
  · have he := h (shiftInput b hb (.inr i)) d z hz v r c hrc
    refine ⟨he.1.trans (congrArg path (Fin.ext ?_)), he.2⟩
    change i.val + b + 1 = i.val + 1 + b
    omega

theorem front (a : Fin (k + 1)) :
    FramedAt obj grade (fun i : Fin (k - a.val + 1) => path ⟨i.val + a.val, by omega⟩)
      (frontDegrees m a) (fun i => f (frontInput a i)) x :=
  h.substring _ (by omega)

theorem back (a : Fin (k + 1)) :
    FramedAt obj grade (fun i : Fin (a.val + 1) => path ⟨i.val, by omega⟩)
      (backDegrees m a) (fun i => f (backInput a i)) x :=
  h.substring 0 (by omega)

variable [DecidableEq n]

theorem series_block :
    series m f x ∈ matrixBlock obj (path (Fin.last k)) (path 0) :=
  series_mem_matrixBlock m path fun i d z hz v r c hrc =>
    ⟨(h i d z hz v r c hrc).1, (h i d z hz v r c hrc).2.1⟩

theorem series_grade :
    series m f x ∈ (matrixCoeff ℝ grade).grade (outputDegree m - p) := by
  refine series_mem_matrixCoeff (obj := fun _ => (0 : Fin 1)) (step := fun _ => 0) ?_
  intro i d z hz v r c hrc
  refine ⟨?_, (h i d z hz v r c hrc).2.2⟩
  cases i <;> simp

/-- Grading in every dimension of the auxiliary standard simplex. -/
theorem faceSeries_grade :
    letI := matrixCoeff ℝ grade
    faceSeries m f x ∈ Raw.grade _ (Matrix n n ℝ) (outputDegree m) := by
  let _ := matrixCoeff ℝ grade
  exact Face.onFaces_grade _ fun _ e => (h.pull e).series_grade

theorem faceSeries_block (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    (faceSeries m f x).val q σ ∈ matrixBlock obj (path (Fin.last k)) (path 0) := by
  simp only [faceSeries, Face.onFaces]
  split
  · exact (h.pull _).series_block
  · exact Submodule.zero_mem _

end FramedAt

end GlobalResolutions.Kernel.Bar
