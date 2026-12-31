module

public import GlobalResolutions.UpperCut
public import GlobalResolutions.StokesWordLimit

@[expose] public section

/-!
# The upper trace as a sum of product integrals

Integrate each cut on its own two ordered domains. The formula uses
the original slot degrees, including zero, before any dimension or
sign calculation for the two shorter words.
-/

open MeasureTheory Set GlobalResolutions.Kernel.Upper

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ}

/-- Contribution with the first k times on the front portion of the path. -/
def upperCut (p : ℝ × Times (m + 1) → Times (m + 2))
    (f : ∀ i, Coefficient E A (m + 1) (q i)) (s : ℕ) (x : E)
    (j : Fin (m + 1)) (k : Fin (n + 2)) : A :=
  cutIntegral (heightTop p f s x j 1) j (seam j.val (m - j.val)) k

theorem upperCut_eq_integral (p : ℝ × Times (m + 1) → Times (m + 2))
    (f : ∀ i, Coefficient E A (m + 1) (q i)) (s : ℕ) (x : E)
    (j : Fin (m + 1)) (k : Fin (n + 2)) :
    upperCut p f s x j k =
      ∫ w in part (n + 1) m k.val (seam j.val (m - j.val)), heightTop p f s x j 1 w :=
  cutIntegral_eq _ j (seam_mem _ _) k

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {f : ∀ i, Coefficient E A (m + 1) (q i)} (hf : ∀ i, Bar.SmoothForm P (f i))
    (hx : x ∈ P) (s : ℕ) (j : Fin (m + 1))

include hf hx

theorem integrable_upperCut (k : Fin (n + 2)) :
    let T := chartOfEq (split_length k) (split_length j) (seam j.val (m - j.val))
    let μ := (measure k.val j.val).prod (measure (n + 1 - k.val) (m - j.val))
    (∀ l, Integrable (heightTop (smoothTheta l) f s x j 1 ∘ T) μ) ∧
      Integrable (heightTop theta f s x j 1 ∘ T) μ := by
  have h := integrable_heightTop hf hx s j (right_mem_Icc.mpr zero_le_one)
  have step {g : Times (n + 1) × Times m → A} (hg : IntegrableOn g (domain (n + 1) m)) :=
    (integrableOn_part_of_eq (split_length k) (split_length j) (seam_mem j.val (m - j.val)) g).mp
      (hg.mono_set (part_subset_domain _ _ _ _))
  exact ⟨fun l => step (h.1 l), step h.2⟩

/-- Partition the clipped upper trace at a fixed height. -/
theorem integral_upper_height :
    (∫ w, heightTop theta f s x j 1 w ∂measure (n + 1) m) =
      ∑ k : Fin (n + 2), upperCut theta f s x j k :=
  integral_eq_sum_cuts (integrable_heightTop hf hx s j (right_mem_Icc.mpr zero_le_one)).2
    j (seam_mem _ _)

theorem integral_smooth_upper_height (l : ℕ) :
    (∫ w, heightTop (smoothTheta l) f s x j 1 w ∂measure (n + 1) m) =
      ∑ k : Fin (n + 2), upperCut (smoothTheta l) f s x j k :=
  integral_eq_sum_cuts ((integrable_heightTop hf hx s j (right_mem_Icc.mpr zero_le_one)).1 l)
    j (seam_mem _ _)

end GlobalResolutions.Kernel.TimeShuffle.Raw
