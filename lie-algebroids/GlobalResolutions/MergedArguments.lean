module

public import GlobalResolutions.MergedDegrees

@[expose] public section

/-!
# Arguments of two adjacent letters under a shuffle

Undo the shuffle on the merged row and split its arguments back
into the two original rows. Every other row keeps its internal order.
-/

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n : ℕ} (q : Fin (n + 1) → ℕ) (i : Fin n)
    (s : Bar.BlockShuffle (q i.castSucc) (q i.succ))

theorem sum_mergedDegree : ∑ j, mergedDegree q i j = ∑ k, q k := by
  simp_rw [mergedDegree_eq_add]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i),
    Fin.sum_univ_succAbove q i.succ, add_comm]

/-- Recover an original argument by reading the shuffle in reverse on the merged row. -/
def splitMergedArg (x : Σ j, Fin (mergedDegree q i j)) : Σ k, Fin (q k) :=
  if h : x.1 = i then
    let a := Fin.cast ((congrArg (mergedDegree q i) h).trans (mergedDegree_self q i)) x.2
    Fin.addCases (motive := fun _ => Σ k, Fin (q k))
      (fun b => ⟨i.castSucc, b⟩) (fun c => ⟨i.succ, c⟩) (s.val.symm a)
  else ⟨i.succ.succAbove x.1, Fin.cast (mergedDegree_ne q h) x.2⟩

private theorem splitMergedArg_left (a : Fin (q i.castSucc)) :
    splitMergedArg q i s ⟨i, mergedPos q i (s.first a)⟩ = ⟨i.castSucc, a⟩ := by
  simp [splitMergedArg, mergedPos, Bar.BlockShuffle.first]

private theorem splitMergedArg_right (b : Fin (q i.succ)) :
    splitMergedArg q i s ⟨i, mergedPos q i (s.second b)⟩ = ⟨i.succ, b⟩ := by
  simp [splitMergedArg, mergedPos, Bar.BlockShuffle.second]

private theorem splitMergedArg_retain {j : Fin n} (hj : j ≠ i)
    (c : Fin (q (i.succ.succAbove j))) :
    splitMergedArg q i s ⟨j, Fin.cast (mergedDegree_ne q hj).symm c⟩ =
      ⟨i.succ.succAbove j, c⟩ := by
  simp [splitMergedArg, hj]

theorem splitMergedArg_bijective : Function.Bijective (splitMergedArg q i s) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_, by simp only [Fintype.card_sigma, Fintype.card_fin, sum_mergedDegree]⟩
  rintro ⟨k, c⟩
  rcases i.succ.eq_self_or_eq_succAbove k with h | ⟨j, h⟩
  · subst k
    exact ⟨_, splitMergedArg_right q i s c⟩
  · by_cases hj : j = i
    · subst j
      rw [i.succ.succAbove_of_castSucc_lt i Fin.castSucc_lt_succ] at h
      subst k
      exact ⟨_, splitMergedArg_left q i s c⟩
    · subst k
      exact ⟨_, splitMergedArg_retain q i s hj c⟩

/-- Merge the two adjacent rows according to their increasing shuffle. -/
def mergeArgEquiv :
    (Σ j, Fin (q j)) ≃ (Σ k, Fin (mergedDegree q i k)) :=
  (Equiv.ofBijective _ (splitMergedArg_bijective q i s)).symm

@[simp] theorem mergeArgEquiv_left (a : Fin (q i.castSucc)) :
    mergeArgEquiv q i s ⟨i.castSucc, a⟩ = ⟨i, mergedPos q i (s.first a)⟩ :=
  (mergeArgEquiv q i s).eq_symm_apply.mp (splitMergedArg_left q i s a).symm

@[simp] theorem mergeArgEquiv_right (b : Fin (q i.succ)) :
    mergeArgEquiv q i s ⟨i.succ, b⟩ = ⟨i, mergedPos q i (s.second b)⟩ :=
  (mergeArgEquiv q i s).eq_symm_apply.mp (splitMergedArg_right q i s b).symm

theorem mergeArgEquiv_retain {j : Fin n} (hj : j ≠ i) (c : Fin (q (i.succ.succAbove j))) :
    mergeArgEquiv q i s ⟨i.succ.succAbove j, c⟩ = ⟨j, Fin.cast (mergedDegree_ne q hj).symm c⟩ :=
  (mergeArgEquiv q i s).eq_symm_apply.mp (splitMergedArg_retain q i s hj c).symm

end GlobalResolutions.Kernel.TimeShuffle.Raw
