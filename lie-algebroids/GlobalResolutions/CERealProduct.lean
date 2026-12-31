module

public import GlobalResolutions.CESignedEvaluation
public import GlobalResolutions.CERealConvolution

@[expose] public section

/-!
# The normalized product on arbitrary real inputs
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] [Algebra ℝ A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]
    [∀ i, Module A (G i)] [∀ i, IsScalarTower ℝ A (G i)]

theorem signedEval_realPairing_word (f g : Split A (duals A G)) {n : ℕ}
    (w : Fin n → Σ i, G i) :
    signedEval A G (realPairing A G f) (realPairing A G g) (coproduct G (word ℝ w)) =
      realPairing A G (f * g) (word ℝ w) := by
  rw [coproduct_word, map_sum, realPairing_mul]
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [map_zsmul, signedEval_tmul A G _ _ (homogeneous_leftWord ℝ w b)
    (homogeneous_rightWord ℝ w b), mul_comm (leftWt w b), smul_smul]

/-- Pulling back to real inputs carries the split product to signed convolution. -/
theorem realPairing_mul_coproduct (f g : Split A (duals A G)) :
    realPairing A G (f * g) =
      signedConvolution A G (realPairing A G f) (realPairing A G g) := by
  apply word_ext ℝ G A
  intro w
  rw [← word_get ℝ w]
  exact (signedEval_realPairing_word A G f g w.get).symm

/-- In the homogeneous formula, the right degree crosses the first coproduct factor. -/
theorem realPairing_mul_weight {q : ℤ} (f : Split A (duals A G))
    {g : Split A (duals A G)} (hg : Homogeneous A (duals A G) q g) (z : Split ℝ G) :
    realPairing A G (f * g) z =
      LinearMap.mul' ℝ A (TensorProduct.map ((realPairing A G f).comp (weightSign G q))
        (realPairing A G g) (coproduct G z)) := by
  rw [realPairing_mul_coproduct]
  exact signedConvolution_weight A G _ _ q
    (fun hy hne => pairing_orthogonal A G hg (inputMap_homogeneous A G hy) hne) z

end GlobalResolutions.Kernel.CE
