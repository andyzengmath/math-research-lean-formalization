module

public import GlobalResolutions.CEWordQuotient
public import GlobalResolutions.CELinearPart

@[expose] public section

/-!
# Words in the full suspended module

Each argument in a word may be a sum of elements of different degrees.
Separate linearity extends the interchange law on homogeneous arguments
to the quotient of words in the direct sum.
-/

open DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

/-- Multiply the images of the direct-sum inputs in their given order. -/
def mixedWord (w : List (⨁ i, G i)) : Split A G :=
  (w.map (linearPart A G)).prod

theorem mixedWord_cons (x : ⨁ i, G i) (w : List (⨁ i, G i)) :
    mixedWord A G (x :: w) = linearPart A G x * mixedWord A G w := by
  simp only [mixedWord, List.map_cons, List.prod_cons]

theorem mixedWord_append (v w : List (⨁ i, G i)) :
    mixedWord A G (v ++ w) = mixedWord A G v * mixedWord A G w := by
  simp only [mixedWord, List.map_append, List.prod_append]

theorem mixedWord_map_of (w : List (Σ i, G i)) :
    mixedWord A G (w.map fun x => DirectSum.of G x.1 x.2) = wordValue A w := by
  simp only [mixedWord, List.map_map, Function.comp_def, linearPart_of, wordValue]

variable (M : Type*) [AddCommGroup M] [Module A M]

/-- Separate linearity and adjacent homogeneous interchange in arbitrary contexts. -/
structure MixedWordLaw (F : List (⨁ i, G i) → M) : Prop where
  add : ∀ (v w : List (⨁ i, G i)) (x y : ⨁ i, G i),
    F (v ++ (x + y) :: w) = F (v ++ x :: w) + F (v ++ y :: w)
  smul : ∀ (v w : List (⨁ i, G i)) (a : A) (x : ⨁ i, G i),
    F (v ++ (a • x) :: w) = a • F (v ++ x :: w)
  swap : ∀ (v w : List (⨁ i, G i)) i j (x : G i) (y : G j),
    F (v ++ DirectSum.of G i x :: DirectSum.of G j y :: w) =
      koszul (degree i * degree j) • F (v ++ DirectSum.of G j y :: DirectSum.of G i x :: w)

theorem mixedWordLaw_of_linear (L : Split A G →ₗ[A] M) :
    MixedWordLaw A G M (fun w => L (mixedWord A G w)) := by
  constructor
  · intro v w x y
    simp only [mixedWord_append, mixedWord_cons, map_add, add_mul, mul_add]
  · intro v w a x
    simp only [mixedWord_append, mixedWord_cons, map_smul, smul_mul_assoc, mul_smul_comm]
  · intro v w i j x y
    simp only [mixedWord_append, mixedWord_cons, linearPart_of]
    rw [← mul_assoc (symbol A G i x), symbol_mul, smul_mul_assoc, mul_smul_comm,
      map_zsmul, mul_assoc (symbol A G j y)]

section

variable {A G M}

private theorem MixedWordLaw.restrict {F : List (⨁ i, G i) → M} (hF : MixedWordLaw A G M F) :
    WordLaw A G M (fun w => F (w.map fun x => DirectSum.of G x.1 x.2)) := by
  constructor
  · intro v w i x y
    simp only [List.map_append, List.map_cons, map_add]
    exact hF.add _ _ _ _
  · intro v w i a x
    simp only [List.map_append, List.map_cons, DirectSum.of_smul]
    exact hF.smul _ _ _ _
  · intro v w i j x y
    simp only [List.map_append, List.map_cons]
    exact hF.swap _ _ _ _ _ _

private theorem MixedWordLaw.zero {F : List (⨁ i, G i) → M} (hF : MixedWordLaw A G M F)
    (v w : List (⨁ i, G i)) : F (v ++ 0 :: w) = 0 := by
  simpa only [zero_smul] using hF.smul v w 0 0

/-- Expand the first mixed entry after a prefix of homogeneous letters. -/
private theorem mixed_agree {F H : List (⨁ i, G i) → M}
    (hF : MixedWordLaw A G M F) (hH : MixedWordLaw A G M H)
    (h : ∀ w : List (Σ i, G i),
      F (w.map fun x => DirectSum.of G x.1 x.2) = H (w.map fun x => DirectSum.of G x.1 x.2))
    (w : List (⨁ i, G i)) : F w = H w := by
  let ι : (Σ i, G i) → (⨁ i, G i) := fun x => DirectSum.of G x.1 x.2
  suffices aux : ∀ v : List (Σ i, G i), F (v.map ι ++ w) = H (v.map ι ++ w) by
    simpa only [List.map_nil, List.nil_append] using aux []
  induction w with
  | nil =>
    intro v
    rw [List.append_nil]
    exact h v
  | cons x w ih =>
    intro v
    induction x using DirectSum.induction_on with
    | zero => rw [hF.zero, hH.zero]
    | of i x =>
      have hs := ih (v ++ [⟨i, x⟩])
      rw [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append, List.nil_append] at hs
      exact hs
    | add x y hx hy => rw [hF.add, hH.add, hx, hy]

end

/-- Universal property of the signed symmetric quotient on the whole direct sum. -/
theorem mixedWord_lift_iff (F : List (⨁ i, G i) → M) :
    (∃! L : Split A G →ₗ[A] M, ∀ w, L (mixedWord A G w) = F w) ↔ MixedWordLaw A G M F := by
  constructor
  · rintro ⟨L, hL, _⟩
    rw [← funext hL]
    exact mixedWordLaw_of_linear A G M L
  · intro hF
    let f : wordForms A G M := ⟨_, (mem_wordForms A G M).mpr hF.restrict⟩
    let L := extendWords A G M f
    have hp (w : List (Σ i, G i)) :
        L (wordValue A w) = F (w.map fun x => DirectSum.of G x.1 x.2) :=
      extendWords_apply A G M f w
    refine ⟨L, ?_, ?_⟩
    · refine mixed_agree (mixedWordLaw_of_linear A G M L) hF ?_
      intro w
      rw [mixedWord_map_of, hp]
    · intro K hK
      apply word_ext A G M
      intro w
      rw [hp, ← mixedWord_map_of, hK]

end GlobalResolutions.Kernel.CE
