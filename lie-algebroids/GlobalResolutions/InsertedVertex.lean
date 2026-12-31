module

public import GlobalResolutions.FunctionInput
public import GlobalResolutions.FunctionCuts
public import GlobalResolutions.BarRearrange

@[expose] public section

/-!
# The finite equality at a vertex

Only words of length two can contribute. The unique merger and the sole
cut have equal signs and multiply the two coefficients in the same order.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar.Inserted

open FunctionWord
open Operation (unary binary)

variable {k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Input k → Forms E A 0) (x : E)

private theorem pair_merger (z : Position k binary.removed) (a : Fin (blocks z.1).length → Fin 1)
    (h : (blocks z.1).length = 2) :
    binary.original m f ⟨z, a⟩ x =
      (-1 : ℝ) ^ (bare m + inputDegree m (input z.1 (slot z 0))) •
        (f (input z.1 (slot z 0)) 0 (x, 0) ![] * f (input z.1 (slot z 1)) 0 (x, 0) ![]) := by
  have hz : z.2.val < (blocks z.1).length - 1 := z.2.isLt
  have hr : (blocks z.result).length = 1 := by
    have he : (blocks z.result).length + 1 = (blocks z.1).length := z.length_result
    omega
  have he : (⟨0, by omega⟩ : Fin (blocks z.result).length) = z.newSlot := Fin.ext (by omega)
  have hp : prefixDegree m z.1 z.2.val = 0 := by
    rw [show z.2.val = 0 by omega]
    simp [prefixDegree]
  rw [Operation.original, Fin.sum_univ_one, Operation.originalPart, Operation.component,
    expanded_zero, word_zero]
  dsimp only
  simp only [vertexTerm, dite_eq_left hr, he, z.input_newSlot, Operation.pieceInputs,
    Change.replace, Pattern.replace_at, chi_unary _ _ hr, zpow_zero, one_smul]
  rw [← binary.sign_eq m z, bare_single _ _ hr, add_zero, Operation.positionSign, hp, add_zero]
  simp only [Operation.localSign, Operation.piece, Fin.eq_zero]
  erw [operand_eq z 0, operand_eq z 1, productPiece_zero_right]
  rw [Subsingleton.elim (0 : Fin 0 → Times 0) ![]]

private theorem pair_cut (z : Position k 1) (a : Fin (blocks z.1).length → Fin 1)
    (h : (blocks z.1).length = 2) :
    allCutTerm m f (0, ⟨atCut z.1 z.2, a⟩) x =
      (-1 : ℝ) ^ (bare m + inputDegree m (input z.1 (slot z 0))) •
        (f (input z.1 (slot z 0)) 0 (x, 0) ![] * f (input z.1 (slot z 1)) 0 (x, 0) ![]) := by
  let u := atCut z.1 z.2
  let b : Fin (blocks u.pair.1.val).length := ⟨0, u.pair.1.property⟩
  let c : Fin (blocks u.pair.2.val).length := ⟨0, u.pair.2.property⟩
  have hz : z.2.val = 0 := by omega
  have hs : u.val.start = 1 := congrArg Nat.succ hz
  have hl := u.length_front.trans hs
  have hr : (blocks u.pair.2.val).length = 1 := by
    have ht := u.length_split.trans h
    omega
  have hb : u.frontPos b = slot z 0 := Fin.ext (by rw [u.frontPos_val]; simp [b, slot, hz])
  have hc : u.backPos c = slot z 1 := Fin.ext (by rw [u.backPos_val]; simp [c, slot, hs, hz])
  have hv (i : Fin 1) : vertex i = 0 := Subsingleton.elim _ _
  change originalCutAtSplit m f 0 0 rfl ⟨u, a⟩ x = _
  rw [split_faces m f 0 0 rfl u a x (Face.whole 0) (Face.whole 0) (fun _ => rfl)
      (fun i => (Nat.zero_add i.val).symm),
    vertex_factor _ _ _ _ _ b hl (Fin.eq_zero _), vertex_factor _ _ _ _ _ c hr (Fin.eq_zero _),
    FunctionWord.cut_sign, Function.comp_apply, u.frontInput_original, Function.comp_apply,
    u.backInput_original, hb, hc, first_degree m u (slot z 0) hs (by simp [slot, hz])]
  simp only [hv, Nat.cast_zero, mul_zero, add_zero]
  rfl

/-- The equation for a fixed homogeneous assignment at a vertex. -/
theorem vertex_word (z : ExpansionIndex 0 k) :
    outputWord m f z x = inputWord m f z x := by
  have hd : unary.originalGroup m f z x = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_contra hn
    have hs := unary.original_support m f ⟨⟨z.1, i⟩, z.2⟩ hn
    have he : (blocks z.1).length = 1 := hs.2.1 rfl
    have : (∑ b, (z.2 b).val) + 2 = (blocks z.1).length + 0 := hs.1
    omega
  rw [outputWord, inputWord, fullFaceOriginal, hd, zero_add, cutOriginalGroup,
    Fin.sum_univ_one, Operation.originalGroup]
  simp only [fullFaceTerm, Pi.zero_apply, Finset.sum_const_zero, zero_sub, neg_inj]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (blocks z.1).length = 2
  · exact (pair_cut m f x ⟨z.1, i⟩ z.2 h).trans (pair_merger m f x ⟨z.1, i⟩ z.2 h).symm
  · apply Eq.trans (b := 0)
    · by_contra hn
      exact h ((allCutTerm_support m f (0, ⟨atCut z.1 i, z.2⟩) hn).2.1 rfl)
    · symm
      by_contra hn
      exact h ((binary.original_support m f ⟨⟨z.1, i⟩, z.2⟩ hn).2.1 rfl)

end GlobalResolutions.Kernel.Bar.Inserted
