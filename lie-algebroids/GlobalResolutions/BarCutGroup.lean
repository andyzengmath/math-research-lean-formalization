module

public import GlobalResolutions.BarOriginalCuts
public import GlobalResolutions.BarPositions

@[expose] public section

/-!
# All cuts at a fixed output dimension

The splitting of the simplex dimension and the interior cut position
are independent finite choices for each original homogeneous word.
Collect them before summing over the form degrees or insertion counts.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {k p : ℕ}

/-- The slot pair starting at i determines the gap after i + 1 letters. -/
def atCut (j : Counts k) (i : Fin ((blocks j).length - 1)) : Cut k := by
  have h : i.val + 1 < (blocks j).length := by omega
  exact ⟨⟨j, i.val + 1, h.le, by simp⟩, Nat.succ_pos _, h⟩

/-- Interior gaps are in bijection with adjacent pairs, also for words
of length zero or one, where both position types are empty. -/
def cutPositionEquiv (k : ℕ) : Position k 1 ≃ Cut k where
  toFun z := atCut z.1 z.2
  invFun u := ⟨u.val.counts, u.val.start - 1, by have := u.property; omega⟩
  left_inv z := by rcases z with ⟨j,i⟩; rfl
  right_inv u := by
    apply Subtype.ext
    exact Occurrence.ext rfl (Nat.sub_add_cancel u.property.1)

/-- Recover the split, original counts, degrees and interior position
from the indices of the separate cut terms. -/
def cutGroupingEquiv (p k : ℕ) :
    (Σ z : ExpansionIndex p k, Fin (p + 1) × Fin ((blocks z.1).length - 1)) ≃
      Fin (p + 1) × OriginalCutIndex p k := by
  refine Equiv.trans ?_ (Equiv.prodCongr (Equiv.refl _)
    (Equiv.sigmaCongrLeft (β := fun u : Cut k =>
      Fin (blocks u.val.counts).length → Fin (p + 1)) (cutPositionEquiv k)))
  exact
    { toFun := fun z => (z.2.1, ⟨⟨z.1.1, z.2.2⟩, z.1.2⟩)
      invFun := fun z => ⟨⟨z.2.1.1, z.2.2⟩, z.1, z.2.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Input k → Forms E A p)

/-- The two face dimensions sum to the original dimension. -/
def cutAtSplit (r q : ℕ) (h : r + q = p) : E → A := by
  subst p
  exact cuts r q m f

def cutWordAtSplit (r q : ℕ) (h : r + q = p) : Cut k → E → A := by
  subst p
  exact cutTerm r q m f

def originalCutAtSplit (r q : ℕ) (h : r + q = p) : OriginalCutIndex p k → E → A := by
  subst p
  exact originalCutTerm r q m f

theorem cutWordAtSplit_eq_sum (r q : ℕ) (h : r + q = p) (u : Cut k) (x : E) :
    cutWordAtSplit m f r q h u x = ∑ a : Fin (blocks u.val.counts).length → Fin (p + 1),
      originalCutAtSplit m f r q h ⟨u, a⟩ x := by
  subst p
  exact cutTerm_eq_original_sum r q m f u x

/-- One contribution before any of the finite groupings. -/
def allCutTerm (z : Fin (p + 1) × OriginalCutIndex p k) : E → A :=
  originalCutAtSplit m f z.1.val (p - z.1.val) (by omega) z.2

def allCuts (x : E) : A :=
  ∑ r : Fin (p + 1), cutAtSplit m f r.val (p - r.val) (by omega) x

/-- Every possible simplex split and interior cut for a fixed degree assignment. -/
def cutOriginalGroup (z : ExpansionIndex p k) (x : E) : A :=
  ∑ r : Fin (p + 1), ∑ i : Fin ((blocks z.1).length - 1),
    allCutTerm m f (r, ⟨atCut z.1 i, z.2⟩) x

/-- Collect the same cuts of the complete word with counts j. -/
def cutGroup (j : Counts k) (x : E) : A :=
  ∑ r : Fin (p + 1), ∑ i : Fin ((blocks j).length - 1),
    cutWordAtSplit m f r.val (p - r.val) (by omega) (atCut j i) x

theorem cutGroup_eq_sum (j : Counts k) (x : E) :
    cutGroup m f j x = ∑ a : Fin (blocks j).length → Fin (p + 1),
      cutOriginalGroup m f ⟨j, a⟩ x := by
  unfold cutGroup cutOriginalGroup
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Eq.trans ?_ (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (i : Fin ((blocks j).length - 1)) (a : Fin (blocks j).length → Fin (p + 1)) =>
      allCutTerm m f (r, ⟨atCut j i, a⟩) x))
  exact Finset.sum_congr rfl fun i _ =>
    cutWordAtSplit_eq_sum m f r.val (p - r.val) (by omega) (atCut j i) x

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace A] {P : Set E} (hf : ∀ i, SmoothForms P (f i)) (hP : UniqueDiffOn ℝ P)

include hf

theorem extends_cutAtSplit (r q : ℕ) (h : r + q = p) : Extends P (cutAtSplit m f r q h) := by
  subst p
  exact extends_cuts r q m f hf

theorem extends_allCuts : Extends P (allCuts m f) := by
  unfold allCuts
  exact extends_sum _ _ fun r _ => extends_cutAtSplit m f hf r.val (p - r.val) (by omega)

include hP

theorem normal_originalCutAtSplit (r q : ℕ) (h : r + q = p) :
    Normal P (originalCutAtSplit m f r q h) (cutAtSplit m f r q h) := by
  subst p
  exact normal_original_cuts r q m f hf hP

theorem normal_allCuts : Normal P (allCutTerm m f) (allCuts m f) := by
  have h (r : Fin (p + 1)) := normal_originalCutAtSplit m f hf hP r.val (p - r.val) (by omega)
  exact (Normal.sigma (J := fun _ : Fin (p + 1) => OriginalCutIndex p k) h hP).reindex
    (Equiv.sigmaEquivProd _ _).symm _ (fun _ => rfl)

theorem normal_cutOriginalGroup : Normal P (cutOriginalGroup m f) (allCuts m f) := by
  have h := (normal_allCuts m f hf hP).reindex (cutGroupingEquiv p k)
    (fun z => allCutTerm m f (z.2.1, ⟨atCut z.1.1 z.2.2, z.1.2⟩)) (fun _ => rfl)
  refine (h.regroup hP).congr_terms fun z x _ => ?_
  exact Fintype.sum_prod_type (fun a : Fin (p + 1) × Fin ((blocks z.1).length - 1) =>
    allCutTerm m f (a.1, ⟨atCut z.1 a.2, z.2⟩) x)

theorem normal_cutGroup : Normal P (cutGroup m f) (allCuts m f) :=
  ((normal_cutOriginalGroup m f hf hP).regroup hP).congr_terms
    (fun j x _ => (cutGroup_eq_sum m f j x).symm)

end GlobalResolutions.Kernel.Bar
