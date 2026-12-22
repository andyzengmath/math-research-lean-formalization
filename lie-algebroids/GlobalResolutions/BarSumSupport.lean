module

public import GlobalResolutions.BarCutGroupSupport
public import GlobalResolutions.BarOriginalSupport
public import GlobalResolutions.BarSums

@[expose] public section

/-!
# Matrix support of the two assembled bar series

Each signed summand has object displacement k and internal degree
`outputDegree m + 1 - p`. These shifts hold for the individual assignments,
the groups with fixed insertion counts, and the two sums independently.
In the original frame they force every nonzero entry into block (k, 0).
-/

open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Kernel.Twist.Grading
open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar

open Operation

variable {p k : ℕ} {E n : Type*} [Fintype n] [DecidableEq n]
    {grade : n → ℤ} {x : E} {m : Fin k → ℤ} {f : Input k → Forms E (Matrix n n ℝ) p}

section Shifts

variable {l : ℕ} {obj : n → Fin (l + 1)}
    (hf : ∀ i, HasShift obj grade (Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1) i)
      (inputDegree m i) (f i) x)

include hf

theorem fullFaceTerm_mem_shift (u : Fin (faceCount p) × ExpansionIndex p k) :
    fullFaceTerm m f u x ∈ shift obj grade k (outputDegree m + 1 - p) := by
  cases p with
  | zero => exact Submodule.zero_mem _
  | succ p => exact originalFaceTerm_mem_shift hf u

theorem fullFaceOriginal_mem_shift (z : ExpansionIndex p k) :
    fullFaceOriginal m f z x ∈ shift obj grade k (outputDegree m + 1 - p) := by
  unfold fullFaceOriginal
  exact Submodule.sum_mem _ fun i _ => fullFaceTerm_mem_shift hf (i, z)

theorem fullFaceGroup_mem_shift (j : Counts k) :
    fullFaceGroup m f j x ∈ shift obj grade k (outputDegree m + 1 - p) := by
  rw [fullFaceGroup_eq_sum]
  exact Submodule.sum_mem _ fun a _ => fullFaceOriginal_mem_shift hf ⟨j, a⟩

theorem fullFaces_mem_shift :
    fullFaces m f x ∈ shift obj grade k (outputDegree m + 1 - p) := by
  cases p with
  | zero => exact Submodule.zero_mem _
  | succ p => exact faces_mem_shift hf

theorem outputTerm_mem_shift (u : OutputIndex p k) :
    outputTerm m f u x ∈ shift obj grade k (outputDegree m + 1 - p) := by
  cases u with
  | inl z => exact fullFaceTerm_mem_shift hf z
  | inr z => exact Submodule.neg_mem _ (allCutTerm_mem_shift hf z)

theorem outputWord_mem_shift (z : ExpansionIndex p k) :
    outputWord m f z x ∈ shift obj grade k (outputDegree m + 1 - p) :=
  Submodule.sub_mem _ (fullFaceOriginal_mem_shift hf z) (cutOriginalGroup_mem_shift hf z)

theorem outputGroup_mem_shift (j : Counts k) :
    outputGroup m f j x ∈ shift obj grade k (outputDegree m + 1 - p) :=
  Submodule.sub_mem _ (fullFaceGroup_mem_shift hf j) (cutGroup_mem_shift hf j)

theorem outputSum_mem_shift :
    outputSum m f x ∈ shift obj grade k (outputDegree m + 1 - p) :=
  Submodule.sub_mem _ (fullFaces_mem_shift hf) (allCuts_mem_shift hf)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} (m f)
    (hs : ∀ i, SmoothForms P (f i)) (hx : x ∈ P)

include hs hx

theorem inputTerm_mem_shift (u : InputIndex p k) :
    inputTerm m f u x ∈ shift obj grade k (outputDegree m + 1 - p) := by
  cases u with
  | inl z => exact Submodule.neg_mem _ (unary.original_mem_shift m f hf hs hx z)
  | inr z => exact Submodule.neg_mem _ (binary.original_mem_shift m f hf hs hx z)

theorem inputWord_mem_shift (z : ExpansionIndex p k) :
    inputWord m f z x ∈ shift obj grade k (outputDegree m + 1 - p) :=
  Submodule.neg_mem _ (Submodule.add_mem _ (unary.originalGroup_mem_shift m f hf hs hx z)
    (binary.originalGroup_mem_shift m f hf hs hx z))

theorem inputGroup_mem_shift (j : Counts k) :
    inputGroup m f j x ∈ shift obj grade k (outputDegree m + 1 - p) :=
  Submodule.neg_mem _ (Submodule.add_mem _ (unary.group_mem_shift m f hf hs hx j)
    (binary.group_mem_shift m f hf hs hx j))

theorem inputSum_mem_shift :
    inputSum m f x ∈ shift obj grade k (outputDegree m + 1 - p) :=
  Submodule.neg_mem _ (Submodule.add_mem _ (unary.total_mem_shift m f hf hs hx)
    (binary.total_mem_shift m f hf hs hx))

end Shifts

variable {obj : n → Fin (k + 1)}
    (hf : ∀ i, HasShift obj grade (Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1) i)
      (inputDegree m i) (f i) x)

include hf

theorem outputSum_endpoints (r c : n) (h : outputSum m f x r c ≠ 0) :
    obj r = Fin.last k ∧ obj c = 0 ∧ grade r - grade c = outputDegree m + 1 - p :=
  endpoints (outputSum_mem_shift hf) r c h

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} (m f)

theorem inputSum_endpoints (hs : ∀ i, SmoothForms P (f i)) (hx : x ∈ P)
    (r c : n) (h : inputSum m f x r c ≠ 0) :
    obj r = Fin.last k ∧ obj c = 0 ∧ grade r - grade c = outputDegree m + 1 - p :=
  endpoints (inputSum_mem_shift m f hf hs hx) r c h

end GlobalResolutions.Kernel.Bar
