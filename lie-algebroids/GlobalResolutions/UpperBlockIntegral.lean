module

public import GlobalResolutions.UpperBlockTop
public import GlobalResolutions.UpperTraceLimit

@[expose] public section

/-!
# The clipped upper integral on a product

The Jacobian in the volume element is exactly the factor needed to
evaluate the original word on the two smaller sets of sample jets.
All cut lengths are included.
-/

open MeasureTheory Set Filter GlobalResolutions.Kernel.Upper
open scoped Topology

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i))

/-- The integrand with the time Jacobian already incorporated. -/
theorem ae_upperCut (s : ℕ) (x : E) (j : Fin (m + 1)) (k : Fin (n + 2)) :
    let c := seam j.val (m - j.val)
    ∀ᵐ w ∂(measure k.val j.val).prod (measure (n + 1 - k.val) (m - j.val)),
      blockTopOfEq (split_length k) (split_length j) f s x w =
        Upper.weight k.val (n + 1 - k.val) c •
          heightTop theta f s x j 1 (chartOfEq (split_length k) (split_length j) c w) := by
  dsimp only
  simp only [heightTop_jet]
  exact ae_blockTop_of_eq (split_length k) (split_length j) j rfl f s x

/-- Unconditional equality of the two Bochner integrals. -/
theorem upperCut_eq_blocks (s : ℕ) (x : E) (j : Fin (m + 1)) (k : Fin (n + 2)) :
    upperCut theta f s x j k =
      ∫ w, blockTopOfEq (split_length k) (split_length j) f s x w
        ∂(measure k.val j.val).prod (measure (n + 1 - k.val) (m - j.val)) := by
  rw [upperCut, cutIntegral, ← integral_smul]
  exact (integral_congr_ae (ae_upperCut f s x j k)).symm

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E} {f}
    (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P) (s : ℕ) (j : Fin (m + 1))

include hf hx

theorem integrable_upper_blocks (k : Fin (n + 2)) :
    Integrable (blockTopOfEq (split_length k) (split_length j) f s x)
      ((measure k.val j.val).prod (measure (n + 1 - k.val) (m - j.val))) := by
  have h := (integrable_upperCut hf hx s j k).2
  exact (h.smul (Upper.weight k.val (n + 1 - k.val) (seam j.val (m - j.val)))).congr
    (EventuallyEq.symm (ae_upperCut f s x j k))

theorem integral_upper_blocks :
    (∫ w, heightTop theta f s x j 1 w ∂measure (n + 1) m) =
      ∑ k : Fin (n + 2), ∫ w, blockTopOfEq (split_length k) (split_length j) f s x w
        ∂(measure k.val j.val).prod (measure (n + 1 - k.val) (m - j.val)) := by
  simp only [integral_upper_height hf hx, upperCut_eq_blocks]

theorem tendsto_upper_blocks [CompleteSpace A] (k : Fin (n + 2)) :
    Tendsto (fun l => upperCut (smoothTheta l) f s x j k) atTop
      (𝓝 (∫ w, blockTopOfEq (split_length k) (split_length j) f s x w
        ∂(measure k.val j.val).prod (measure (n + 1 - k.val) (m - j.val)))) := by
  rw [← upperCut_eq_blocks]
  exact tendsto_upperCut hf hx s j k

end GlobalResolutions.Kernel.TimeShuffle.Raw
