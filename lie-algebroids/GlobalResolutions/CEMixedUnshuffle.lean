module

public import GlobalResolutions.CEUnshuffle
import GlobalResolutions.CEGrading
import GlobalResolutions.CEWordIndex
import GlobalResolutions.CEWordQuotient

@[expose] public section

/-!
# Unshuffles for arbitrary CE functionals

Orthogonality in different weights lets each right subword supply its own
degree in the tensor evaluation sign. The resulting sum is additive in
both functionals.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A : Type*} [CommRing A] {G : ℕ → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] {n : ℕ}

/-- Agreement on every indexed word determines the linear map. -/
theorem indexed_word_ext {M : Type*} [AddCommGroup M] [Module A M]
    {L K : Split A G →ₗ[A] M}
    (h : ∀ {n : ℕ} (w : Fin n → Σ i, G i), L (word A w) = K (word A w)) : L = K :=
  word_ext A G M fun w => by simpa only [word_get] using h w.get

/-- The evaluation of the shuffle product, with both signs determined by the cut. -/
def shuffleValue (L K : Split A G →ₗ[A] A) (w : Fin n → Σ i, G i) : A :=
  ∑ c : Fin n → Bool, koszul (cross w c + rightWt w c * leftWt w c) •
    (L (leftWord A w c) * K (rightWord A w c))

theorem shuffleValue_add_left (L L' K : Split A G →ₗ[A] A) (w : Fin n → Σ i, G i) :
    shuffleValue (L + L') K w = shuffleValue L K w + shuffleValue L' K w := by
  simp only [shuffleValue, LinearMap.add_apply, add_mul, zsmul_add, Finset.sum_add_distrib]

theorem shuffleValue_add_right (L K K' : Split A G →ₗ[A] A) (w : Fin n → Σ i, G i) :
    shuffleValue L (K + K') w = shuffleValue L K w + shuffleValue L K' w := by
  simp only [shuffleValue, LinearMap.add_apply, mul_add, zsmul_add, Finset.sum_add_distrib]

variable {E : ℕ → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]

/-- The homogeneous product formula determines the product on all cochains. -/
theorem pair_mul_mixed [Algebra ℝ A]
    (P : Split A E →ₗ[A] Split A G →ₗ[A] A)
    (hOrtho : ∀ {p q f c}, Homogeneous A E p f → Homogeneous A G q c → p ≠ q → P f c = 0)
    (hProduct : ∀ {p q f g}, Homogeneous A E p f → Homogeneous A E q g →
      ∀ {n : ℕ} (w : Fin n → Σ i, G i), P (f * g) (word A w) = ∑ c : Fin n → Bool,
        koszul (cross w c + q * leftWt w c) • (P f (leftWord A w c) * P g (rightWord A w c)))
    (f g : Split A E) {n : ℕ} (w : Fin n → Σ i, G i) :
    P (f * g) (word A w) = shuffleValue (P f) (P g) w := by
  induction f using (grading A E).grade.induction with
  | add x y hx hy =>
    simp only [add_mul, map_add, LinearMap.add_apply, shuffleValue_add_left, hx, hy]
  | hom p f hf =>
    change Homogeneous A E p f at hf
    induction g using (grading A E).grade.induction with
    | add x y hx hy =>
      simp only [mul_add, map_add, LinearMap.add_apply, shuffleValue_add_right, hx, hy]
    | hom q g hg =>
      change Homogeneous A E q g at hg
      rw [hProduct hf hg, shuffleValue]
      refine Finset.sum_congr rfl ?_
      intro c _
      by_cases hq : q = rightWt w c
      · rw [hq]
      · simp only [hOrtho hg (homogeneous_rightWord A w c) hq, mul_zero, smul_zero]

end GlobalResolutions.Kernel.CE
