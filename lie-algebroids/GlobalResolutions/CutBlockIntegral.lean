module

public import GlobalResolutions.CutFactorization
public import GlobalResolutions.CutIntegral

@[expose] public section

/-!
# Integrals of the factored coefficient

Use the original order in the bilinear integral. Transport the two
length equalities only after integrating the separate factors.
-/

open Set MeasureTheory

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

open Cut

variable {l r a b N m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}

section

variable {q : Fin (l + r) → ℕ} {f : ∀ i, Coefficient E A (a + b + 1) (q i)}
    (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P) (s : ℕ)

include hf hx

theorem integrable_blockTop :
    Integrable (blockTop f s x) ((measure l a).prod (measure r b)) := by
  have h := (integrable_front hf hx s).mul_prod (integrable_back hf hx 0)
  exact (h.smul ((-1 : ℝ) ^ (a * r))).congr
    (Filter.Eventually.of_forall fun w => (blockTop_factor f s x w).symm)

theorem integral_blockTop [CompleteSpace A] :
    (∫ w, blockTop f s x w ∂(measure l a).prod (measure r b)) =
      Cut.product l r a b f s x := by
  simp only [blockTop_factor]
  rw [integral_smul, integral_pair hf hx, Cut.product]

end

theorem integral_blockTop_of_eq [CompleteSpace A] (hn : l + r = N) (hm : a + b = m)
    {q : Fin N → ℕ} {f : ∀ i, Coefficient E A (m + 1) (q i)}
    (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P) (s : ℕ) :
    (∫ w, blockTopOfEq hn hm f s x w ∂(measure l a).prod (measure r b)) =
      productOfEq hn hm f s x := by
  subst N m
  exact integral_blockTop hf hx s

end GlobalResolutions.Kernel.TimeShuffle.Raw
