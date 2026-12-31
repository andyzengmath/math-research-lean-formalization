module

public import GlobalResolutions.CEPairingWeight
public import GlobalResolutions.CEMixedUnshuffle

@[expose] public section

/-!
# The convolution product of Section 2

For two homogeneous cochains the exponent contains the weight of
the second cochain times the weight of the left subword.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

theorem pairing_mul_word {p q : ℤ} {f g : Split A (duals A G)}
    (hf : Homogeneous A (duals A G) p f) (hg : Homogeneous A (duals A G) q g)
    {n : ℕ} (w : Fin n → Σ i, G i) :
    pairing A G (f * g) (word A w) = ∑ c : Fin n → Bool,
      koszul (cross w c + q * leftWt w c) •
        (pairing A G f (leftWord A w c) * pairing A G g (rightWord A w c)) := by
  refine pair_mul_word (pairing A G) (fun i x => insertInput A G i x) ?_
    (pairing_orthogonal A G) (pairing_last A G) (insertInput_degree A G)
    (insertInput_mul A G) hf hg w
  intro u v
  rw [pairing_one, pairing_one, pairing_one, map_mul]

theorem pairing_mul [Algebra ℝ A] (f g : Split A (duals A G))
    {n : ℕ} (w : Fin n → Σ i, G i) :
    pairing A G (f * g) (word A w) =
      shuffleValue (pairing A G f) (pairing A G g) w :=
  pair_mul_mixed (pairing A G) (pairing_orthogonal A G) (pairing_mul_word A G) f g w

end GlobalResolutions.Kernel.CE
