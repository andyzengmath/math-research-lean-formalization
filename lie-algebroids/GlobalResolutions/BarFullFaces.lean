module

public import GlobalResolutions.BarOriginalFaces

@[expose] public section

/-!
# The alternating coboundary in every dimension

The full differential contributes no face in dimension zero. In higher
dimensions retain both outer faces and the assignments on the original
simplex before restriction.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {k p : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Input k → Forms E A p)

def faceCount : ℕ → ℕ
  | 0 => 0
  | p + 1 => p + 2

/-- A homogeneous term with its omitted vertex. -/
def fullFaceTerm : Fin (faceCount p) × ExpansionIndex p k → E → A :=
  match p, f with
  | 0, _ => 0
  | _ + 1, g => originalFaceTerm m g

def fullFaceOriginal (z : ExpansionIndex p k) (x : E) : A :=
  ∑ i, fullFaceTerm m f (i, z) x

def fullFaceGroup : Counts k → E → A :=
  match p, f with
  | 0, _ => 0
  | _ + 1, g => faceGroup m g

def fullFaces : E → A :=
  match p, f with
  | 0, _ => 0
  | _ + 1, g => faces m g

theorem fullFaceGroup_eq_sum (j : Counts k) (x : E) :
    fullFaceGroup m f j x = ∑ a, fullFaceOriginal m f ⟨j, a⟩ x := by
  cases p with
  | zero => simp [fullFaceGroup, fullFaceOriginal, fullFaceTerm]
  | succ p =>
    change (∑ i, faceTerm m f (i, j) x) =
      ∑ a : Fin (blocks j).length → Fin (p + 2), ∑ i, originalFaceTerm m f (i, ⟨j, a⟩) x
    simp_rw [faceTerm_eq_original_sum]
    exact Finset.sum_comm

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace A] {P : Set E} (hf : ∀ i, SmoothForms P (f i)) (hP : UniqueDiffOn ℝ P)

include hf

theorem extends_fullFaces : Extends P (fullFaces m f) := by
  cases p with
  | zero => exact extends_zero
  | succ p => exact extends_faces m f hf

include hP

theorem normal_fullFaces : Normal P (fullFaceTerm m f) (fullFaces m f) := by
  cases p with
  | zero => exact Normal.zero
  | succ p => exact normal_original_faces m f hf hP

theorem normal_fullFaceOriginal : Normal P (fullFaceOriginal m f) (fullFaces m f) := by
  let e := (Equiv.sigmaEquivProd (ExpansionIndex p k) (Fin (faceCount p))).trans
    (Equiv.prodComm _ _)
  exact ((normal_fullFaces m f hf hP).reindex e
    (fun z => fullFaceTerm m f (z.2, z.1)) (fun _ => rfl)).regroup hP

theorem normal_fullFaceGroup : Normal P (fullFaceGroup m f) (fullFaces m f) :=
  ((normal_fullFaceOriginal m f hf hP).regroup hP).congr_terms
    (fun j x _ => (fullFaceGroup_eq_sum m f j x).symm)

end GlobalResolutions.Kernel.Bar
