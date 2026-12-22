module

public import GlobalResolutions.KernelSeries
public import GlobalResolutions.ProductWord

@[expose] public section

/-!
# Normal convergence from single-slot bounds

The algebra can vary with word length. The values after linear extraction
lie in a fixed complete space. The derivative order lives independently
of the number of labels recorded in the discrete word.
-/

open Filter Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel

open NormalSeries

variable {E F J L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {p k d : ℕ} {formDegree : L → ℕ}

/-- At each admissible word, take a finite sum of ordered products with
linear output maps. Its integration domain uses the full word length. -/
structure ProductFamily (U : Set E) (A : ℕ → Type*) (F J L : Type*)
    [∀ N, NormedRing (A N)] [∀ N, NormedAlgebra ℝ (A N)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (formDegree : L → ℕ) (p k d : ℕ) where
  words : ∀ n, Finset (WordCount.Word L formDegree p k d n)
  term : ∀ n (w : WordCount.Word L formDegree p k d n),
    ProductWord U (A (n + w.higher + k)) F J (n + w.higher + k) (p - 1)

namespace ProductFamily

variable {A : ℕ → Type*} [∀ N, NormedRing (A N)] [∀ N, NormedAlgebra ℝ (A N)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : ProductFamily U A F J L formDegree p k d)

/-- For each compact set and order the same bound works in every slot of
every selected word, independently of the connection count. -/
def SlotBounds : Prop :=
  ∀ K ⊆ U, IsCompact K → ∀ m : ℕ, ∃ R : ℝ, 0 ≤ R ∧
    ∀ n w, w ∈ S.words n → (S.term n w).FactorBounds K m R

variable [Fintype J]

def OutputBounds : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n w, w ∈ S.words n → (S.term n w).outputCost ≤ C

variable [FiniteDimensional ℝ E] [CompleteSpace F]

/-- The actual integrated family, with derivative measurability derived
from value measurability. -/
def family (hU : IsOpen U) : Family U F L formDegree p k d where
  words := S.words
  term n w := (S.term n w).toWord hU

/-- The product rule supplies exponent m in the full word length. -/
theorem controlled (hU : IsOpen U) (out : S.OutputBounds) (slots : S.SlotBounds) :
    (S.family hU).Controlled := by
  obtain ⟨C, hC, ho⟩ := out
  intro K hKU hK m
  obtain ⟨R, hR, h⟩ := slots K hKU hK m
  refine ⟨C, R, m, hC, hR, ?_⟩
  intro n w hw
  refine ((S.term n w).bounded hU hKU hR (h n w hw)).mono ?_
  intro t ht x hx
  exact (ht x hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (ho n w hw) (by positivity)) (by positivity))

variable [Fintype L]

/-- The factorial estimate for the n-th group in the chart, including an empty K. -/
theorem factorial_estimate (hU : IsOpen U) (out : S.OutputBounds) (slots : S.SlotBounds)
    {K : Set E} (hKU : K ⊆ U) (hK : IsCompact K) (m : ℕ) :
    ∃ (C : ℝ) (B : ℕ), 0 ≤ C ∧ ∀ n : ℕ,
      (⨆ x : K, ‖iteratedFDeriv ℝ m ((S.family hU).group n) x‖) ≤
        C * (1 + (n : ℝ)) ^ B * C ^ n / n.factorial := by
  obtain ⟨C, B, hC, bound⟩ := (S.controlled hU out slots).derivatives hU K hKU hK m
  exact ⟨C, B, hC, fun n => Real.iSup_le (fun x => bound n x x.property)
    (majorant_nonneg hC B n)⟩

/-- Lemma 9.5 for ordered products with compact-local single-slot bounds. -/
theorem smooth_series (hU : IsOpen U) (out : S.OutputBounds) (slots : S.SlotBounds) :
    let g := (S.family hU).group
    ContDiffOn ℝ ∞ (fun x => ∑' n, g n x) U ∧
    (∀ m : ℕ, EqOn (iteratedFDeriv ℝ m (fun x => ∑' n, g n x))
      (fun x => ∑' n, iteratedFDeriv ℝ m (g n) x) U) ∧
    ∀ K ⊆ U, IsCompact K → ∀ m : ℕ, TendstoUniformlyOn
      (fun N x => ∑ n ∈ Finset.range N, iteratedFDeriv ℝ m (g n) x)
      (iteratedFDeriv ℝ m (fun x => ∑' n, g n x)) atTop K :=
  Family.smooth_series (S.controlled hU out slots) hU

end ProductFamily

end GlobalResolutions.Kernel
