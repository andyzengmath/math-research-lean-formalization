module

public import GlobalResolutions.CollisionAxes
public import GlobalResolutions.RowCrossings
public import GlobalResolutions.MergedArguments

@[expose] public section

/-!
# Transport of labels at a collision

The face parameters and the shorter word have equally many axes.
A refinement uses their common ordinal order and splits the arguments
of the merged row according to a single shuffle.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n : ℕ}

/-- Folding two adjacent slots removes just their mutual comparison. -/
theorem lt_iff_foldSlot (i : Fin n) (j k : Fin (n + 1)) :
    j < k ↔ foldSlot i j < foldSlot i k ∨ j = i.castSucc ∧ k = i.succ := by
  rcases i.succ.eq_self_or_eq_succAbove j with hj | ⟨a, hj⟩ <;>
    rcases i.succ.eq_self_or_eq_succAbove k with hk | ⟨b, hk⟩ <;>
    subst j <;> subst k <;>
    simp only [foldSlot_right, foldSlot_retain]
  · simp [Fin.ext_iff]
  all_goals
    unfold Fin.succAbove
    split_ifs <;>
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.lt_def, Fin.ext_iff, and_true] at * <;> omega

variable {m : ℕ} {q : Fin (n + 1) → ℕ}

/-- The slot of the transported argument is obtained by folding the two neighbors. -/
theorem mergeArgEquiv_slot (i : Fin n) (s : Bar.BlockShuffle (q i.castSucc) (q i.succ))
    (x : Σ j, Fin (q j)) :
    (mergeArgEquiv q i s x).1 = foldSlot i x.1 := by
  obtain ⟨k, a⟩ := x
  rcases i.succ.eq_self_or_eq_succAbove k with h | ⟨j, h⟩
  · subst k
    simp
  · by_cases hj : j = i
    · subst j
      rw [Fin.succAbove_succ_self] at h
      subst k
      simp
    · subst k
      rw [mergeArgEquiv_retain q i s hj]
      exact (foldSlot_retain i j).symm

/-- The longer word refines a merged assignment if each argument keeps
its axis after the two changes of index. -/
def Refines (i : Fin n) (e : Assignment q m) (u : Assignment (mergedDegree q i) (m + 1))
    (s : Bar.BlockShuffle (q i.castSucc) (q i.succ)) : Prop :=
  ∀ x, faceAxis n m (e x) = u (mergeArgEquiv q i s x)

namespace Refines

variable {i : Fin n} {e : Assignment q m} {u : Assignment (mergedDegree q i) (m + 1)}
    {s : Bar.BlockShuffle (q i.castSucc) (q i.succ)}
    (h : Refines i e u s)

include h

theorem left (a : Fin (q i.castSucc)) :
    faceAxis n m (e ⟨i.castSucc, a⟩) = u ⟨i, mergedPos q i (s.first a)⟩ := by
  rw [h, mergeArgEquiv_left]

theorem right (a : Fin (q i.succ)) :
    faceAxis n m (e ⟨i.succ, a⟩) = u ⟨i, mergedPos q i (s.second a)⟩ := by
  rw [h, mergeArgEquiv_right]

theorem retain {j : Fin n} (hj : j ≠ i) (a : Fin (q (i.succ.succAbove j))) :
    faceAxis n m (e ⟨i.succ.succAbove j, a⟩) =
      u ⟨j, Fin.cast (mergedDegree_ne q hj).symm a⟩ := by
  rw [h, mergeArgEquiv_retain q i s hj]

/-- The increasing order of the merged row is exactly the order obtained
by sorting the original labels through the inverse shuffle. -/
theorem sorted_iff :
    StrictMono (Fin.append (label e i.castSucc) (label e i.succ) ∘ s.val.symm) ↔
      StrictMono (label u i) := by
  let z := Fin.append (label e i.castSucc) (label e i.succ)
  have hz (k : Fin (q i.castSucc + q i.succ)) :
      (z k).val = (label u i (mergedPos q i (s.val k))).val := by
    cases k using Fin.addCases with
    | left a =>
      rw [show z (Fin.castAdd _ a) = label e i.castSucc a from Fin.append_left _ _ _]
      exact (faceAxis_val _).symm.trans (congrArg (fun x => (finSumFinEquiv x).val) (h.left a))
    | right b =>
      rw [show z (Fin.natAdd _ b) = label e i.succ b from Fin.append_right _ _ _]
      exact (faceAxis_val _).symm.trans (congrArg (fun x => (finSumFinEquiv x).val) (h.right b))
  have he (k l : Fin (q i.castSucc + q i.succ)) :
      (z ∘ s.val.symm) k < (z ∘ s.val.symm) l ↔
      label u i (mergedPos q i k) < label u i (mergedPos q i l) := by
    simp only [Function.comp_apply, Fin.lt_def, hz, Equiv.apply_symm_apply]
  have hs : Function.Surjective (mergedPos q i) :=
    (finCongr (mergedDegree_self q i).symm).surjective
  constructor
  · intro hc k l
    obtain ⟨k, rfl⟩ := hs k
    obtain ⟨l, rfl⟩ := hs l
    exact fun hkl => (he k l).mp (hc ((strictMono_mergedPos q i).lt_iff_lt.mp hkl))
  · exact fun hc k l hkl => (he k l).mpr (hc (strictMono_mergedPos q i hkl))

theorem crossings (hu : Increasing u) : rowCrossings e i.castSucc i.succ = s.inversions :=
  (s.inversions_merge (h.sorted_iff.mpr (hu i))).symm

end Refines

end GlobalResolutions.Kernel.TimeShuffle.Raw
