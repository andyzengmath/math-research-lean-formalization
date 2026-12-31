module

public import GlobalResolutions.BarFaces
public import GlobalResolutions.Barycentric

@[expose] public section

/-!
# Barycentric and ordered coordinates

The ordered coordinate with Lean index i is the sum of the weights
strictly after vertex i. Consecutive differences, with endpoints 1
and 0, recover all weights even on a proper face.
-/

open Set
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {p : ℕ}

/-- Consecutive vertices differ by a coordinate vector. -/
theorem vertex_step (i : Fin p) :
    vertex i.succ - vertex i.castSucc = (Pi.basisFun ℝ (Fin p)) i := by
  funext j
  simp only [vertex, Pi.sub_apply, Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff,
    Pi.basisFun_apply, Pi.single_apply]
  rcases lt_trichotomy j i with h | rfl | h
  · simp [h, h.le, h.ne]
  · simp
  · simp [h.not_ge, h.not_gt, h.ne']

/-- The linear change of coordinates on weights of any total mass. -/
def ofWeights (w : Fin (p + 1) → ℝ) : Times p :=
  ∑ j, w j • vertex j

theorem ofWeights_apply (w : Fin (p + 1) → ℝ) (i : Fin p) :
    ofWeights w i = ∑ j with i.castSucc < j, w j := by
  simp [ofWeights, Finset.sum_apply, vertex, Finset.sum_filter]

/-- Barycentric coordinates on the entire ambient affine chart. -/
def weights (x : Times p) (j : Fin (p + 1)) : ℝ :=
  Face.pad x j.castSucc - Face.pad x j.succ

theorem sum_weights (x : Times p) : ∑ j, weights x j = 1 := by
  unfold weights
  rw [Finset.sum_sub_distrib]
  have h := Fin.sum_univ_succ (Face.pad x)
  rw [Fin.sum_univ_castSucc] at h
  simp only [Face.pad, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last] at h ⊢
  linarith

theorem weights_nonneg {x : Times p} (hx : x ∈ ordered p) (j : Fin (p + 1)) :
    0 ≤ weights x j := by
  apply sub_nonneg.mpr
  have hs : ∀ i, (Fin.snoc x (0 : ℝ) : Times (p + 1)) i ∈ Icc (0 : ℝ) 1 := by
    intro i
    cases i using Fin.lastCases with
    | last => simp
    | cast i => simpa only [Fin.snoc_castSucc] using hx.1 i (mem_univ _)
  cases j using Fin.cases with
  | zero => simpa [Face.pad] using (hs 0).2
  | succ i =>
    simp only [Face.pad, Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc]
    generalize hi : i.succ = k
    cases k using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact (hx.1 i (mem_univ _)).1
    | cast k =>
      rw [Fin.snoc_castSucc]
      exact hx.2 (Fin.castSucc_le_castSucc_iff.mp (hi ▸ (Fin.castSucc_lt_succ (i := i)).le))

@[simp] theorem ofWeights_weights (x : Times p) : ofWeights (weights x) = x := by
  simp only [ofWeights, weights, sub_smul, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun j => Face.pad x j.succ • vertex j)]
  simp only [Face.pad, Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc,
    Fin.snoc_last, zero_smul, add_zero, show vertex (0 : Fin (p + 1)) = 0 by
      funext i; simp [vertex], smul_zero, zero_add]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← smul_sub, vertex_step]
  funext i
  simp [Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply]

theorem ofWeights_mem_ordered {w : Fin (p + 1) → ℝ} (hw : ∀ j, 0 ≤ w j)
    (ht : ∑ j, w j = 1) : ofWeights w ∈ ordered p := by
  constructor
  · intro i _
    rw [ofWeights_apply]
    exact ⟨Finset.sum_nonneg fun j _ => hw j, ht ▸
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => hw j)⟩
  · intro i j hij
    rw [ofWeights_apply, ofWeights_apply]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hw k)
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Fin.castSucc_le_castSucc_iff.mpr hij).trans_lt (Finset.mem_filter.mp hk).2⟩

private theorem pad_ofWeights (w : Fin (p + 1) → ℝ) (ht : ∑ j, w j = 1) (i : Fin (p + 2)) :
    Face.pad (ofWeights w) i = ∑ j with i ≤ j.castSucc, w j := by
  cases i using Fin.cases with
  | zero => simp [Face.pad, ht]
  | succ i =>
    simp only [Face.pad, Fin.cons_succ, Fin.succ_le_castSucc_iff]
    cases i using Fin.lastCases with
    | last => simp [not_lt.mpr (Fin.le_last _)]
    | cast i => rw [Fin.snoc_castSucc, ofWeights_apply]

theorem weights_ofWeights (w : Fin (p + 1) → ℝ) (ht : ∑ j, w j = 1) :
    weights (ofWeights w) = w := by
  funext i
  simp only [weights, pad_ofWeights w ht, Fin.castSucc_le_castSucc_iff,
    Fin.succ_le_castSucc_iff, Finset.sum_filter, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rcases hji.lt_or_gt with h | h
    · simp [h.not_ge, h.not_gt]
    · simp [h, h.le]
  · simp

/-- The real simplex of the integration functor in ordered coordinates. -/
def orderedEquiv (p : ℕ) : Integration.Points ⦋p⦌ ≃ ordered p where
  toFun t := ⟨ofWeights t.weights, ofWeights_mem_ordered (fun i => t.nonneg i)
    t.total_of_fintype⟩
  invFun x := ⟨Finsupp.equivFunOnFinite.symm (weights x), fun i => weights_nonneg x.property i,
    by rw [Finsupp.sum_fintype _ _ (by simp)]; exact sum_weights x.val⟩
  left_inv t := by
    apply Convexity.StdSimplex.ext
    ext i
    exact congrFun (weights_ofWeights t.weights t.total_of_fintype) i
  right_inv x := Subtype.ext (ofWeights_weights x.val)

end GlobalResolutions.Kernel.Bar
