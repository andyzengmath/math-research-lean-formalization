module

public import GlobalResolutions.BarOriginalInputs
public import GlobalResolutions.BarCombine
public import GlobalResolutions.BarFullFaces
public import GlobalResolutions.BarCutGroup
public import GlobalResolutions.BarCutSign

@[expose] public section

/-!
# The two signed bar series of a framed word

The local operations use b₁ = −d and b₂ with the left total-degree
sign. After the bare unsuspension multiply both sides by −1, so the
output coboundary has positive sign as in the displayed scalar equation.
The input and output sums below are defined independently.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

open Operation

variable {p k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Input k → Forms E A p)

abbrev InputIndex (p k : ℕ) := Original p k 0 ⊕ Original p k 1

abbrev OutputIndex (p k : ℕ) :=
  (Fin (faceCount p) × ExpansionIndex p k) ⊕ (Fin (p + 1) × OriginalCutIndex p k)

/-- A differential or an adjacent merger, at a specified position and assignment. -/
def inputTerm (u : InputIndex p k) (x : E) : A :=
  -(Sum.elim (unary.original m f) (binary.original m f) u x)

/-- A full face or the product for a word cut and a simplex split. -/
def outputTerm : OutputIndex p k → E → A :=
  Sum.elim (fullFaceTerm m f) (fun z x => -allCutTerm m f z x)

/-- Input side at fixed insertion counts and all original form degrees. -/
def inputWord (z : ExpansionIndex p k) (x : E) : A :=
  -(unary.originalGroup m f z x + binary.originalGroup m f z x)

def outputWord (z : ExpansionIndex p k) (x : E) : A :=
  fullFaceOriginal m f z x - cutOriginalGroup m f z x

def inputGroup (j : Counts k) (x : E) : A :=
  -(unary.group m f j x + binary.group m f j x)

def outputGroup (j : Counts k) (x : E) : A :=
  fullFaceGroup m f j x - cutGroup m f j x

/-- The finite sum over all types and object positions of changes. -/
def inputSum (x : E) : A :=
  -(unary.total m f x + binary.total m f x)

/-- Full coboundary and products of the two series at every cut. -/
def outputSum (x : E) : A :=
  fullFaces m f x - allCuts m f x

theorem outputGroup_eq_sum (j : Counts k) (x : E) :
    outputGroup m f j x = ∑ a, outputWord m f ⟨j, a⟩ x := by
  simp only [outputGroup, fullFaceGroup_eq_sum, cutGroup_eq_sum, outputWord,
    Finset.sum_sub_distrib]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} (hf : ∀ i, SmoothForms P (f i))

include hf

theorem inputGroup_eq_sum (j : Counts k) {x : E} (hx : x ∈ P) :
    inputGroup m f j x = ∑ a, inputWord m f ⟨j, a⟩ x := by
  simp only [inputGroup, Operation.group_eq_original_sum _ m f hf j hx, inputWord,
    Finset.sum_neg_distrib, Finset.sum_add_distrib]

variable [FiniteDimensional ℝ E] [CompleteSpace A] (hP : UniqueDiffOn ℝ P)

theorem extends_inputSum : Extends P (inputSum m f) :=
  ((unary.extends_total m f hf).add (binary.extends_total m f hf)).neg

theorem extends_outputSum : Extends P (outputSum m f) :=
  (extends_fullFaces m f hf).sub (extends_allCuts m f hf)

include hP

/-- Absolute convergence with every derivative before grouping by word. -/
theorem normal_inputTerm : Normal P (inputTerm m f) (inputSum m f) :=
  ((unary.normal_original m f hf hP).disjointSum
    (binary.normal_original m f hf hP) hP).neg hP

theorem normal_outputTerm : Normal P (outputTerm m f) (outputSum m f) := by
  unfold outputSum outputTerm
  simpa only [sub_eq_add_neg] using
    (normal_fullFaces m f hf hP).disjointSum ((normal_allCuts m f hf hP).neg hP) hP

/-- Both sides grouped over the very same original homogeneous assignments. -/
theorem normal_inputWord : Normal P (inputWord m f) (inputSum m f) :=
  ((unary.normal_originalGroup m f hf hP).add
    (binary.normal_originalGroup m f hf hP) hP).neg hP

theorem normal_outputWord : Normal P (outputWord m f) (outputSum m f) :=
  (normal_fullFaceOriginal m f hf hP).sub (normal_cutOriginalGroup m f hf hP) hP

theorem normal_inputGroup : Normal P (inputGroup m f) (inputSum m f) :=
  ((normal_inputWord m f hf hP).regroup hP).congr_terms
    (fun j _ hx => (inputGroup_eq_sum m f hf j hx).symm)

theorem normal_outputGroup : Normal P (outputGroup m f) (outputSum m f) :=
  ((normal_outputWord m f hf hP).regroup hP).congr_terms
    (fun j x _ => (outputGroup_eq_sum m f j x).symm)

/-- Transfer the finite homogeneous identities to the infinite sums.
The hypothesis is the pointwise word identity, before summing insertions. -/
theorem sums_eq_of_words {x : E} (hx : x ∈ P)
    (hw : ∀ z, outputWord m f z x = inputWord m f z x) :
    outputSum m f x = inputSum m f x := by
  rw [(normal_outputWord m f hf hP).eqOn_tsum hx, (normal_inputWord m f hf hP).eqOn_tsum hx]
  exact tsum_congr hw

end GlobalResolutions.Kernel.Bar
