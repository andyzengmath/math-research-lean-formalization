module

public import GlobalResolutions.CERealPairing
public import GlobalResolutions.CEPairingUnshuffle
public import GlobalResolutions.CEWordIndex

@[expose] public section

/-!
# The signed convolution formula on the real symmetric input

The input quotient respects the two ordered products in every cut.
The sign from unshuffling is separate from the graded tensor sign.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] [Algebra ℝ A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    [∀ i, Module ℝ (G i)] [∀ i, IsScalarTower ℝ A (G i)]

variable {n : ℕ}

theorem inputMap_word (w : Fin n → Σ i, G i) :
    inputMap A G (word ℝ w) = word A w := by
  rw [← wordValue_ofFn, inputMap_wordValue, wordValue_ofFn]

theorem inputMap_left (w : Fin n → Σ i, G i) (b : Fin n → Bool) :
    inputMap A G (leftWord ℝ w b) = leftWord A w b := by
  rw [leftWord, map_list_prod, List.map_ofFn, leftWord]
  simp only [Function.comp_def, apply_ite (inputMap A G), wordSymbol, inputMap_symbol, map_one]

theorem inputMap_right (w : Fin n → Σ i, G i) (b : Fin n → Bool) :
    inputMap A G (rightWord ℝ w b) = rightWord A w b := by
  rw [rightWord, map_list_prod, List.map_ofFn, rightWord]
  simp only [Function.comp_def, apply_ite (inputMap A G), wordSymbol, inputMap_symbol, map_one]

theorem realPairing_mul_word {p q : ℤ} {f g : Split A (duals A G)}
    (hf : Homogeneous A (duals A G) p f) (hg : Homogeneous A (duals A G) q g)
    (w : Fin n → Σ i, G i) :
    realPairing A G (f * g) (word ℝ w) = ∑ b : Fin n → Bool,
      (koszul (cross w b) * koszul (q * leftWt w b)) •
        (realPairing A G f (leftWord ℝ w b) * realPairing A G g (rightWord ℝ w b)) := by
  simp only [realPairing_apply, inputMap_word, pairing_mul_word A G hf hg, inputMap_left,
    inputMap_right, koszul_add]

theorem realPairing_mul (f g : Split A (duals A G)) (w : Fin n → Σ i, G i) :
    realPairing A G (f * g) (word ℝ w) = ∑ b : Fin n → Bool,
      (koszul (cross w b) * koszul (rightWt w b * leftWt w b)) •
        (realPairing A G f (leftWord ℝ w b) * realPairing A G g (rightWord ℝ w b)) := by
  simp only [realPairing_apply, inputMap_word, pairing_mul, shuffleValue, inputMap_left,
    inputMap_right, koszul_add]

end GlobalResolutions.Kernel.CE
