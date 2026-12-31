module

public import GlobalResolutions.CEDecalageValues

@[expose] public section

/-!
# Graded antisymmetry and suspended symmetry
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

private theorem degree_sign (i j : ℕ) :
    koszul ((i : ℤ) + j) * -koszul ((i : ℤ) * j) = koszul (degree i * degree j) := by
  rw [← koszul_add_one, ← koszul_add, degree, degree]
  congr 1
  ring

variable {G} {l : List (⨁ i, G i) → ⨁ i, G i}

private theorem MultilinearLaw.decalage_pair (h : MultilinearLaw G l)
    (v w : List (⨁ i, G i)) (i j : ℕ) (x : G i) (y : G j) :
    CE.applyDecalage G l (v ++ DirectSum.of G i x :: DirectSum.of G j y :: w) =
      koszul (((w.length : ℤ) + 1) * i + w.length * (j : ℤ)) •
        l (decalageInputs G (w.length + 2) v ++ DirectSum.of G i x ::
          DirectSum.of G j y :: decalageInputs G 0 w) := by
  have hy := h.zsmul (decalageInputs G (w.length + 2) v ++ [DirectSum.of G i x])
    (decalageInputs G 0 w) (koszul (w.length * (j : ℤ))) (DirectSum.of G j y)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hy
  simp only [CE.applyDecalage, decalageInputs_append, decalageInputs, List.length_cons,
    Nat.add_zero, Nat.cast_succ, slotSign_of, h.zsmul]
  rw [koszul_add, mul_smul]
  exact congrArg (fun z => koszul (((w.length : ℤ) + 1) * i) • z) hy

private theorem MultilinearLaw.decalage_swap (h : MultilinearLaw G l)
    (i j : ℕ) (x : G i) (y : G j) (s : ℤ)
    (hs : ∀ v w, l (v ++ DirectSum.of G i x :: DirectSum.of G j y :: w) =
      s • l (v ++ DirectSum.of G j y :: DirectSum.of G i x :: w))
    (v w : List (⨁ i, G i)) :
    CE.applyDecalage G l (v ++ DirectSum.of G i x :: DirectSum.of G j y :: w) =
      (koszul ((i : ℤ) + j) * s) •
        CE.applyDecalage G l (v ++ DirectSum.of G j y :: DirectSum.of G i x :: w) := by
  rw [h.decalage_pair, h.decalage_pair, hs, ← mul_smul, ← mul_smul]
  congr 1
  rw [mul_right_comm _ s, ← koszul_add]
  have he (r : ℤ) : (i : ℤ) + j + ((r + 1) * j + r * i) =
      (r + 1) * i + r * j + (j + (j : ℤ)) := by ring
  rw [he, koszul_add _ ((j : ℤ) + j), koszul_add (j : ℤ), koszul_sq, mul_one]

theorem BracketLaw.suspend (h : BracketLaw G l) :
    MixedWordLaw ℝ G (⨁ i, G i) (applyDecalage G l) := by
  have hm := h.toMultilinearLaw.applyDecalage
  refine ⟨hm.add, hm.smul, ?_⟩
  intro v w i j x y
  rw [← degree_sign]
  exact h.toMultilinearLaw.decalage_swap i j x y _ (fun u z => h.swap u z i j x y) v w

theorem bracketLaw_of_suspended
    (h : MixedWordLaw ℝ G (⨁ i, G i) l)
    (hd : ∀ (w : List (Σ i, G i)) i, degree i ≠ inputWeight w - 1 →
      l (slotInputs G w) i = 0) :
    BracketLaw G (applyDecalage G l) := by
  have hm : MultilinearLaw G l := ⟨h.add, h.smul⟩
  have h₀ : l [] = 0 := by
    apply DirectSum.ext
    intro i
    exact hd [] i (by
      simp only [degree, inputWeight, List.map_nil, List.sum_nil]
      omega)
  refine ⟨hm.applyDecalage, h₀, ?_, ?_⟩
  · intro v w i j x y
    have hs := hm.decalage_swap i j x y _ (fun u z => h.swap u z i j x y) v w
    rwa [← degree_sign, ← mul_assoc, koszul_sq, one_mul] at hs
  · intro w i hi
    have hn : degree i ≠ inputWeight w - 1 := by
      rw [degree, inputWeight_slots]
      omega
    rw [hm.applyDecalage_slots, DirectSum.smul_apply, hd w i hn, smul_zero]

end GlobalResolutions.Kernel.CE
