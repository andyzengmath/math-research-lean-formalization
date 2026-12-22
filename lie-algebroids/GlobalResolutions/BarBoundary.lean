module

public import GlobalResolutions.BarFaces
public import GlobalResolutions.BarSeries
public import GlobalResolutions.BarExtension

@[expose] public section

/-!
# The full alternating sum over faces

A term records the omitted vertex and the original insertion counts.
The form degrees can be expanded before summing over the faces. The
same limit and derivative estimates hold after collecting all face
terms with a given insertion history.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {p k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Input k → Forms E A (p + 1))

/-- Restrict every input along the same codimension-one face. -/
def faceInput (i : Fin (p + 2)) (a : Input k) : Forms E A p :=
  (Face.omitVertex i).pull (f a)

/-- One face term of the full coboundary, before the overall bar sign. -/
def faceTerm (z : Fin (p + 2) × Counts k) (x : E) : A :=
  (-1 : ℝ) ^ z.1.val • word m (faceInput f z.1) z.2 x

/-- An independent choice of form degree in every slot of one face term. -/
def faceExpanded (z : Fin (p + 2) × ExpansionIndex p k) (x : E) : A :=
  (-1 : ℝ) ^ z.1.val • expanded m (faceInput f z.1) z.2 x

/-- The coboundary of the word with counts j. -/
def faceGroup (j : Counts k) (x : E) : A :=
  ∑ i, faceTerm m f (i, j) x

/-- The full coboundary of the sum, including both outer faces. -/
def faces (x : E) : A :=
  ∑ i : Fin (p + 2), (-1 : ℝ) ^ i.val • series m (faceInput f i) x

theorem faceTerm_eq_sum (i : Fin (p + 2)) (j : Counts k) (x : E) :
    faceTerm m f (i, j) x =
      ∑ a : Fin (blocks j).length → Fin (p + 1), faceExpanded m f (i, ⟨j, a⟩) x := by
  rw [faceTerm, word_eq_sum, Finset.smul_sum]
  rfl

theorem faceGroup_eq_sum (j : Counts k) (x : E) :
    faceGroup m f j x = ∑ a : Fin (blocks j).length → Fin (p + 1),
      ∑ i, faceExpanded m f (i, ⟨j, a⟩) x := by
  simp_rw [faceGroup, faceTerm_eq_sum]
  exact Finset.sum_comm

/-- On an edge the first summand omits the initial vertex. -/
theorem faces_edge (f : Input k → Forms E A 1) (x : E) :
    faces m f x = series m (faceInput f 0) x - series m (faceInput f 1) x := by
  change (∑ i : Fin 2, (-1 : ℝ) ^ i.val • series m (faceInput f i) x) = _
  rw [Fin.sum_univ_two]
  simp [sub_eq_add_neg]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace A] {P : Set E} (hf : ∀ a, SmoothForms P (f a)) (hP : UniqueDiffOn ℝ P)

include hf

theorem extends_faces : Extends P (faces m f) := by
  unfold faces
  exact extends_sum _ _ fun i _ =>
    (extends_series m (faceInput f i) (fun a => (hf a).pull _)).smul _

include hP

/-- Absolute and uniform convergence with all external derivatives, over
arbitrary finite subsets of the face and homogeneous word indices. -/
theorem normal_faces_expanded : Normal P (faceExpanded m f) (faces m f) := by
  have h (i : Fin (p + 2)) : Normal P (fun z => faceExpanded m f (i, z))
      (fun x => (-1 : ℝ) ^ i.val • series m (faceInput f i) x) :=
    (normal_expanded m (faceInput f i) (fun a => (hf a).pull _) hP).smul hP ((-1 : ℝ) ^ i.val)
  exact (Normal.sigma (J := fun _ => ExpansionIndex p k) h hP).reindex
    (Equiv.sigmaEquivProd _ _).symm _ (fun _ => rfl)

/-- Collect all form degrees with the same omitted vertex and insertion counts. -/
theorem normal_faces : Normal P (faceTerm m f) (faces m f) := by
  let e := (Equiv.sigmaAssocProd (γ := fun (_ : Fin (p + 2)) (j : Counts k) =>
      Fin (blocks j).length → Fin (p + 1))).trans (Equiv.sigmaEquivProd _ _)
  have h := (normal_faces_expanded m f hf hP).reindex e
    (fun z => faceExpanded m f (z.1.1, ⟨z.1.2, z.2⟩)) (fun _ => rfl)
  exact (h.regroup hP).congr_terms (fun z x _ => (faceTerm_eq_sum m f z.1 z.2 x).symm)

/-- Sum over the omitted vertices before summing over insertion counts. -/
theorem normal_faces_grouped : Normal P (faceGroup m f) (faces m f) := by
  let e := (Equiv.sigmaEquivProd (Counts k) (Fin (p + 2))).trans (Equiv.prodComm _ _)
  exact ((normal_faces m f hf hP).reindex e
    (fun z => faceTerm m f (z.2, z.1)) (fun _ => rfl)).regroup hP

end GlobalResolutions.Kernel.Bar
