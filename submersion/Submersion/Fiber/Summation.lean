module

public import Submersion.Fiber.Multipliers
public import Submersion.Division.Vanishing
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smooth synthesis from rapid coefficients

Localizing by a fixed bump converts compact convergence of all
derivatives into the global bounds for termwise differentiation.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Fiber

open Function

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type}
  {w : ι → ℝ} {f : ι → E → ℂ}

def SummableWeight (w : ι → ℝ) := Summable (fun i ↦ 1 / (w i)^2)

theorem Rapid.bound (h : Rapid w f) {K : Set E} (cp : IsCompact K) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, x ∈ K →
      ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C * (1 / (w i)^2) := by
  obtain ⟨C,hc,b⟩ := h.decay K cp k 2
  refine ⟨C,hc,fun i x hx ↦ ?_⟩
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos (h.pos i) _), mul_comm]
  exact b i x hx

theorem Rapid.summable (h : Rapid w f) (s : SummableWeight w) (x : E) :
    Summable (fun i ↦ f i x) := by
  obtain ⟨C,_,b⟩ := h.bound (isCompact_singleton (x := x)) 0
  apply Summable.of_norm_bounded ((show Summable _ from s).mul_left C)
  intro i
  simpa only [norm_iteratedFDeriv_zero] using b i _ (mem_singleton _)

theorem Rapid.compact_sum (h : Rapid w f) (s : SummableWeight w)
    {K : Set E} (cp : IsCompact K) (off : ∀ i x, x ∉ K → f i =ᶠ[𝓝 x] (fun _ ↦ 0)) :
    ContDiff ℝ ∞ (fun x ↦ ∑' i, f i x) := by
  choose C hc b using h.bound cp
  refine contDiff_tsum h.smooth
    (fun k _ ↦ (show Summable _ from s).mul_left (C k)) ?_
  intro k i x _
  by_cases hx : x ∈ K
  · exact b k i x hx
  rw [Division.flat_of_local (off i x hx), norm_zero]
  exact mul_nonneg (hc k) (by positivity)

theorem Rapid.sum [FiniteDimensional ℝ E] (h : Rapid w f) (s : SummableWeight w) :
    ContDiff ℝ ∞ (fun x ↦ ∑' i, f i x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let χ : ContDiffBump x := ⟨1,2,one_pos,one_lt_two⟩
  let g : E → ℂ := fun y ↦ χ y
  have sg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have off (i : ι) (y : E) (hy : y ∉ tsupport χ) :
      (fun z ↦ g z * f i z) =ᶠ[𝓝 y] fun _ ↦ 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    simp [g, show χ z = 0 from hz]
  have t := (h.localize sg).compact_sum s χ.hasCompactSupport off
  apply t.contDiffAt.congr_of_eventuallyEq
  filter_upwards [χ.eventuallyEq_one] with z hz
  simp [g, show χ z = 1 from hz]

end Submersion.Fiber
