module

public import GlobalResolutions.CollisionRows

@[expose] public section

/-!
# Refining an assignment at two adjacent letters

The inverse sorts the two adjacent rows. The merged assignment
and the shuffle together recover every original label.
-/

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n m : ℕ} {q : Fin (n + 1) → ℕ}

/-- Split one row of an increasing assignment using the given shuffle. -/
def refineSorted (i : Fin n) (u : SortedAssignment (mergedDegree q i) (m + 1))
    (s : Bar.BlockShuffle (q i.castSucc) (q i.succ)) : SortedAssignment q m :=
  ⟨((mergeArgEquiv q i s).trans u.val).trans (faceAxis n m).symm,
    Refines.increasing (s := s) (u := u.val)
      (fun _ => (faceAxis n m).apply_symm_apply _) u.property⟩

theorem refineSorted_spec (i : Fin n) (u : SortedAssignment (mergedDegree q i) (m + 1))
    (s : Bar.BlockShuffle (q i.castSucc) (q i.succ)) :
    Refines i (refineSorted i u s).val u.val s :=
  fun _ => (faceAxis n m).apply_symm_apply _

theorem refineSorted_bijective (q : Fin (n + 1) → ℕ) (m : ℕ) (i : Fin n) :
    Function.Bijective
      (fun p : SortedAssignment (mergedDegree q i) (m + 1) ×
        Bar.BlockShuffle (q i.castSucc) (q i.succ) => refineSorted i p.1 p.2) := by
  constructor
  · rintro ⟨u, s⟩ ⟨v, t⟩ he
    change refineSorted i u s = refineSorted i v t at he
    have hu := refineSorted_spec i u s
    rw [he] at hu
    have hv := refineSorted_spec i v t
    have unique := existsUnique_rowShuffle (refineSorted i v t).property
      (Fin.castSucc_lt_succ (i := i))
    have hst : s = t := unique.unique
      ⟨hu.sorted_iff.mpr (u.property i), hu.crossings u.property⟩
      ⟨hv.sorted_iff.mpr (v.property i), hv.crossings v.property⟩
    subst t
    refine Prod.ext (Subtype.ext (Equiv.ext ?_)) rfl
    intro y
    obtain ⟨x, rfl⟩ := (mergeArgEquiv q i s).surjective y
    exact (hu x).symm.trans (hv x)
  · intro e
    obtain ⟨s, ⟨hs, _⟩, _⟩ := existsUnique_rowShuffle e.property
      (Fin.castSucc_lt_succ (i := i))
    let u := ((mergeArgEquiv q i s).symm.trans e.val).trans (faceAxis n m)
    have h : Refines i e.val u s := by
      intro x
      simp [u]
    let v : SortedAssignment (mergedDegree q i) (m + 1) :=
      ⟨u, h.merged_increasing e.property hs⟩
    refine ⟨(v, s), Subtype.ext (Equiv.ext ?_)⟩
    intro x
    exact (faceAxis n m).injective (((refineSorted_spec i v s) x).trans (h x).symm)

/-- Every increasing assignment on a repeated-time face occurs exactly
once, for one merged assignment and one internal shuffle. -/
def refinementEquiv (q : Fin (n + 1) → ℕ) (m : ℕ) (i : Fin n) :
    SortedAssignment (mergedDegree q i) (m + 1) × Bar.BlockShuffle (q i.castSucc) (q i.succ)
      ≃ SortedAssignment q m :=
  Equiv.ofBijective _ (refineSorted_bijective q m i)

@[simp] theorem refinementEquiv_apply (i : Fin n)
    (u : SortedAssignment (mergedDegree q i) (m + 1))
    (s : Bar.BlockShuffle (q i.castSucc) (q i.succ)) :
    refinementEquiv q m i (u, s) = refineSorted i u s :=
  rfl

end GlobalResolutions.Kernel.TimeShuffle.Raw
