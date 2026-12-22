module

public import GlobalResolutions.BarCutGroup
public import GlobalResolutions.BarVanishing

@[expose] public section

/-!
# Form-degree support of the coboundary and cut terms

Each vertex factor uses exactly one slot, of degree zero. A factor on
a positive-dimensional simplex uses only positive degrees. Counting on
the original word therefore gives exactly one zero-form for each vertex
factor, and the same total-degree equation as on the input side.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar

variable {k p q n : ℕ}

private theorem count_degreeEmbedding (hr : p ≤ q) (a : Fin n → Fin (p + 1))
    (hv : p = 0 → n = 1) (hp : 0 < p → ∀ i, a i ≠ 0) :
    (List.ofFn (degreeEmbedding hr n a)).count 0 = if p = 0 then 1 else 0 := by
  by_cases h : p = 0
  · subst p
    have he (i) : degreeEmbedding hr n a i = 0 :=
      Fin.ext (congrArg (fun t : Fin 1 => t.val) (Fin.eq_zero (a i)))
    simp [he, hv rfl]
  · rw [ite_eq_right h, List.count_eq_zero, List.mem_ofFn, not_exists]
    exact fun i hi => hp (Nat.pos_of_ne_zero h) i
      (Fin.ext (congrArg (fun t : Fin (q + 1) => t.val) hi))

namespace Cut

variable (u : Cut k)

theorem ofFn_splice {V : Type*} (a : Fin (blocks u.pair.1.val).length → V)
    (b : Fin (blocks u.pair.2.val).length → V) :
    List.ofFn (u.splice a b) = List.ofFn a ++ List.ofFn b :=
  (List.ofFn_congr u.length_split (Fin.append a b)).symm.trans (List.ofFn_fin_append a b)

theorem sum_joinDegrees (a : CutDegrees p q u.index u.pair) :
    (∑ i, (u.joinDegrees p q a i).val) = (∑ i, (a.1 i).val) + ∑ i, (a.2 i).val := by
  rw [← (finCongr u.length_split).sum_comp, Fin.sum_univ_add]
  simp [joinDegrees, splice]
  rfl

end Cut

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {x : E}

/-- A zero-form survives a face restriction in the integral only when
the face is a vertex. The original simplex then has dimension one. -/
theorem originalFaceTerm_support (m : Fin k → ℤ) (f : Input k → Forms E A (p + 1))
    (z : Fin (p + 2) × ExpansionIndex (p + 1) k) (h : originalFaceTerm m f z x ≠ 0) :
    (∑ i, (z.2.2 i).val) + 2 = (blocks z.2.1).length + (p + 1) ∧
      (p = 0 → (blocks z.2.1).length = 1) ∧
      (List.ofFn z.2.2).count 0 = if p = 0 then 1 else 0 := by
  have hz : z ∈ Set.range (faceEmbedding p k) := by
    by_contra hn
    exact h (congrFun (originalFaceTerm_zero m f z hn) x)
  obtain ⟨⟨i, j, a⟩, rfl⟩ := hz
  rw [originalFaceTerm_embed, faceExpanded] at h
  have hs := expanded_support m (faceInput f i) ⟨j, a⟩ (right_ne_zero_of_smul h)
  exact ⟨congrArg Nat.succ hs.1, hs.2.1,
    count_degreeEmbedding (Nat.le_succ p) a hs.2.1 hs.2.2⟩

/-- A vertex at either end forces the cut next to that end. The number
of original zero-form slots equals the number of vertex factors. -/
theorem originalCutTerm_support (p q : ℕ) (m : Fin k → ℤ) (f : Input k → Forms E A (p + q))
    (z : OriginalCutIndex (p + q) k) (h : originalCutTerm p q m f z x ≠ 0) :
    (∑ i, (z.2 i).val) + 2 = (blocks z.1.val.counts).length + (p + q) ∧
      (p = 0 → z.1.val.start = 1) ∧
      (q = 0 → z.1.val.start + 1 = (blocks z.1.val.counts).length) ∧
      (List.ofFn z.2).count 0 = (if p = 0 then 1 else 0) + (if q = 0 then 1 else 0) := by
  have hz : z ∈ Set.range (cutEmbedding p q k) := by
    by_contra hn
    exact h (congrFun (originalCutTerm_zero p q m f z hn) x)
  obtain ⟨⟨u, a, b⟩, rfl⟩ := hz
  rw [originalCutTerm_embed, cutExpanded] at h
  have hf := expanded_support (frontDegrees m u.index) (cutFront p q f u.index)
    ⟨u.pair.1.val, a⟩ (left_ne_zero_of_mul (right_ne_zero_of_smul h))
  have hb := expanded_support (backDegrees m u.index) (cutBack p q f u.index)
    ⟨u.pair.2.val, b⟩ (right_ne_zero_of_mul (right_ne_zero_of_smul h))
  dsimp only at hf hb
  refine ⟨?_, fun hp => u.length_front.symm.trans (hf.2.1 hp), fun hq => ?_, ?_⟩
  · change (∑ i, (u.joinDegrees p q (a, b) i).val) + 2 =
      (blocks u.val.counts).length + (p + q)
    rw [u.sum_joinDegrees, ← u.length_split]
    dsimp only
    omega
  · exact (congrArg₂ (· + ·) u.length_front.symm (hb.2.1 hq).symm).trans u.length_split
  · change (List.ofFn (u.splice (degreeEmbedding (Face.front p q).dim_le _ a)
        (degreeEmbedding (Face.back p q).dim_le _ b))).count 0 = _
    rw [u.ofFn_splice, List.count_append, count_degreeEmbedding _ a hf.2.1 hf.2.2,
      count_degreeEmbedding _ b hb.2.1 hb.2.2]

variable (m : Fin k → ℤ)

/-- Two vertex factors require two original function slots, one on each side. -/
theorem originalCutTerm_vertices (f : Input k → Forms E A 0) (z : OriginalCutIndex 0 k)
    (h : originalCutTerm 0 0 m f z x ≠ 0) :
    (blocks z.1.val.counts).length = 2 ∧ (List.ofFn z.2).count 0 = 2 := by
  obtain ⟨_, hl, hr, hz⟩ := originalCutTerm_support 0 0 m f z h
  exact ⟨(hr rfl).symm.trans (congrArg Nat.succ (hl rfl)), hz⟩

variable (f : Input k → Forms E A p)

private theorem originalCutAtSplit_support (r q : ℕ) (he : r + q = p) (z : OriginalCutIndex p k)
    (h : originalCutAtSplit m f r q he z x ≠ 0) :
    (∑ i, (z.2 i).val) + 2 = (blocks z.1.val.counts).length + p ∧
      (p = 0 → (blocks z.1.val.counts).length = 2) ∧
      (0 < p → (List.ofFn z.2).count 0 ≤ 1) := by
  subst p
  obtain ⟨hs, hl, hr, hz⟩ := originalCutTerm_support r q m f z h
  refine ⟨hs, fun hp => ?_, fun hp => ?_⟩
  · exact (hr (by omega)).symm.trans (congrArg Nat.succ (hl (by omega)))
  · rw [hz]
    split_ifs <;> omega

theorem allCutTerm_support (z : Fin (p + 1) × OriginalCutIndex p k)
    (h : allCutTerm m f z x ≠ 0) :
    (∑ i, (z.2.2 i).val) + 2 = (blocks z.2.1.val.counts).length + p ∧
      (p = 0 → (blocks z.2.1.val.counts).length = 2) ∧
      (0 < p → (List.ofFn z.2.2).count 0 ≤ 1) :=
  originalCutAtSplit_support m f z.1.val (p - z.1.val) (by omega) z.2 h

/-- The support bounds persist after summing over the split and the position. -/
theorem cutOriginalGroup_support (z : ExpansionIndex p k) (h : cutOriginalGroup m f z x ≠ 0) :
    (∑ i, (z.2 i).val) + 2 = (blocks z.1).length + p ∧
      (p = 0 → (blocks z.1).length = 2) ∧
      (0 < p → (List.ofFn z.2).count 0 ≤ 1) := by
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
  exact allCutTerm_support m f (r, ⟨atCut z.1 i, z.2⟩) hi

end GlobalResolutions.Kernel.Bar
