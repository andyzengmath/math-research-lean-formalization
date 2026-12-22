module

public import GlobalResolutions.BarEdgeOutputCuts
public import GlobalResolutions.BarSums

@[expose] public section

/-!
# Output of the finite bar equation on an edge

When the word is a single function, its alternating coboundary gives
both endpoints. For longer words the only possible contributions are
the cuts with a function alone at the initial or final vertex.
-/

open GlobalResolutions.Kernel.Twist
open scoped Classical

noncomputable section

namespace GlobalResolutions.Kernel.Bar.Edge

variable {k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private theorem single_function (m : Fin k → ℤ) (f : Input k → Forms E A 1)
    (j : Counts k) (a : Fin (blocks j).length → Fin 2) (i : Fin (blocks j).length)
    (hj : (blocks j).length = 1) (hi : a i = 0) (x : E) :
    outputWord m f ⟨j, a⟩ x = (-1 : ℝ) ^ bare m •
      (value (f (input j i)) x 0 - value (f (input j i)) x 1) := by
  have hcut : cutOriginalGroup m f ⟨j, a⟩ x = 0 := by
    have : IsEmpty (Fin ((blocks j).length - 1)) := by simp [hj]
    simp only [cutOriginalGroup, Fintype.sum_empty, Finset.sum_const_zero]
  have hv₀ : vertex ((Face.omitVertex (0 : Fin 2)).vertices 0) = (fun _ => 1 - (0 : ℝ)) := by
    funext t
    rw [Fin.eq_zero t]
    simp [vertex, show (Face.omitVertex (0 : Fin 2)).vertices 0 = 1 from rfl]
  have hv₁ : vertex ((Face.omitVertex (1 : Fin 2)).vertices 0) = (fun _ => 1 - (1 : ℝ)) := by
    funext t
    rw [Fin.eq_zero t]
    simp [vertex, show (Face.omitVertex (1 : Fin 2)).vertices 0 = 0 from rfl]
  rw [outputWord, hcut, sub_zero]
  change (∑ b : Fin 2, originalFaceTerm m f (b, ⟨j, a⟩) x) = _
  rw [Fin.sum_univ_two]
  simp only [originalFaceTerm, originalExpanded_endpoint _ _ hv₀ m f j a i hj hi x,
    originalExpanded_endpoint _ _ hv₁ m f j a i hj hi x]
  simp [sub_eq_add_neg]

private theorem longer_word (m : Fin k → ℤ) (f : Input k → Forms E A 1)
    (j : Counts k) (a : Fin (blocks j).length → Fin 2)
    (hj : 1 < (blocks j).length) (x : E) : fullFaceOriginal m f ⟨j, a⟩ x = 0 := by
  change (∑ b : Fin 2, originalFaceTerm m f (b, ⟨j, a⟩) x) = _
  refine Finset.sum_eq_zero fun b _ => ?_
  by_contra h
  exact hj.ne' ((originalFaceTerm_support m f (b, ⟨j, a⟩) h).2.1 rfl)

private theorem cut_sum (m : Fin k → ℤ) (f : Input k → Forms E A 1)
    (j : Counts k) (a : Fin (blocks j).length → Fin 2) (i : Fin (blocks j).length)
    (hj : 1 < (blocks j).length) (hi : a i = 0) (ha : ∀ b, b ≠ i → a b = 1) (x : E) :
    let l := (letters j f x).take i.val
    let r := (letters j f x).drop (i.val + 1)
    let u := value (f (input j i)) x
    (-cutOriginalGroup m f ⟨j, a⟩ x) =
      (-1 : ℝ) ^ (bare m + prefixDegree m j i.val) • endpoints l u r := by
  let first : Fin ((blocks j).length - 1) := ⟨0, by omega⟩
  let last : Fin ((blocks j).length - 1) := ⟨(blocks j).length - 2, by omega⟩
  have hl : (atCut j last).val.start + 1 = (blocks j).length := by
    change (blocks j).length - 2 + 1 + 1 = _
    omega
  have off₀ (z : Fin ((blocks j).length - 1)) (hz : z ≠ first) :
      originalCutTerm 0 1 m f ⟨atCut j z, a⟩ x = 0 := by
    by_contra h
    have he : z.val + 1 = 1 := (originalCutTerm_support 0 1 m f ⟨atCut j z, a⟩ h).2.1 rfl
    exact hz (Fin.ext (Nat.succ.inj he))
  have off₁ (z : Fin ((blocks j).length - 1)) (hz : z ≠ last) :
      originalCutTerm 1 0 m f ⟨atCut j z, a⟩ x = 0 := by
    by_contra h
    have he : z.val + 1 + 1 = (blocks j).length :=
      (originalCutTerm_support 1 0 m f ⟨atCut j z, a⟩ h).2.2.1 rfl
    exact hz (Fin.ext (show z.val = (blocks j).length - 2 by omega))
  have lnil : (letters j f x).take i.val = [] ↔ i.val = 0 := by
    rw [← List.length_eq_zero_iff, List.length_take, letters, List.length_map, labels_length]
    omega
  have rnil : (letters j f x).drop (i.val + 1) = [] ↔ i.val + 1 = (blocks j).length := by
    rw [List.drop_eq_nil_iff, letters, List.length_map, labels_length]
    omega
  dsimp only [cutOriginalGroup]
  rw [Fin.sum_univ_two]
  change -((∑ z, originalCutTerm 0 1 m f ⟨atCut j z, a⟩ x) +
      ∑ z, originalCutTerm 1 0 m f ⟨atCut j z, a⟩ x) = _
  rw [Fintype.sum_eq_single first off₀, Fintype.sum_eq_single last off₁,
    originalCut_first m f (atCut j first) a i hi ha rfl x,
    originalCut_last m f (atCut j last) a i hi ha hl x]
  simp only [atCut, endpoints, lnil, rnil, smul_sub]
  by_cases h₁ : i.val + 1 = (blocks j).length <;>
    simp only [h₁, ↓reduceIte] <;> split_ifs <;> simp [sub_eq_add_neg, add_comm]

/-- The complete homogeneous output on an edge is the signed difference
of the endpoints at which the unique function can occur. -/
theorem outputWord_edge [CompleteSpace A] (m : Fin k → ℤ) (f : Input k → Forms E A 1)
    (j : Counts k) (a : Fin (blocks j).length → Fin 2) (i : Fin (blocks j).length)
    (hi : a i = 0) (ha : ∀ b, b ≠ i → a b = 1) (x : E) :
    let l := (letters j f x).take i.val
    let r := (letters j f x).drop (i.val + 1)
    let g := f (input j i)
    let u := value g x
    outputWord m f ⟨j, a⟩ x = (-1 : ℝ) ^ (bare m + prefixDegree m j i.val) • endpoints l u r := by
  by_cases hj : (blocks j).length = 1
  · have h₀ : i.val = 0 := by omega
    have hn : (letters j f x).drop 1 = [] :=
      List.drop_eq_nil_iff.mpr (by rw [letters, List.length_map, labels_length, hj])
    dsimp only
    rw [single_function m f j a i hj hi]
    simp [h₀, hn, prefixDegree, endpoints]
  · have hl : 1 < (blocks j).length := lt_of_le_of_ne i.pos (Ne.symm hj)
    rw [outputWord, longer_word m f j a hl, zero_sub]
    exact cut_sum m f j a i hl hi ha x

end GlobalResolutions.Kernel.Bar.Edge
