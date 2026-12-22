module

public import GlobalResolutions.NormalSeries

@[expose] public section

/-!
# Restriction of normally convergent series to corner charts

A smooth extension to a common open neighborhood determines the derivatives
within the chart. The summands and their sum both restrict by the same rule.
-/

open Filter Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.NormalSeries.DerivativeBoundsOn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S U K : Set E} {f g : ℕ → E → F}

/-- Within derivatives on a set with unique differentials agree with the derivatives
of any smooth extension to an open neighborhood. -/
theorem within_eq_extension {u v : E → F} (hU : IsOpen U)
    (hv : ContDiffOn ℝ ∞ v U) (hS : UniqueDiffOn ℝ S) (hSU : S ⊆ U)
    (heq : EqOn u v S) (m : ℕ) :
    EqOn (iteratedFDerivWithin ℝ m u S) (iteratedFDeriv ℝ m v) S := by
  intro x hx
  refine (iteratedFDerivWithin_congr heq hx m).trans ?_
  exact iteratedFDerivWithin_eq_iteratedFDeriv hS
    ((hv.contDiffAt (hU.mem_nhds (hSU hx))).of_le (by simp)) hx

/-- A common smooth extension gives the same factorial bound for the derivatives within
the parameter set. Applying `FactorialBound.summable_sup_norm` gives normal convergence. -/
theorem restrict_factorial (b : DerivativeBoundsOn g U) (hU : IsOpen U)
    (hg : ∀ n, ContDiffOn ℝ ∞ (g n) U) (hS : UniqueDiffOn ℝ S) (hSU : S ⊆ U)
    (h : ∀ n, EqOn (f n) (g n) S) (hKS : K ⊆ S) (hK : IsCompact K) (m : ℕ) :
    FactorialBound (fun n => iteratedFDerivWithin ℝ m (f n) S) K := by
  obtain ⟨C, B, hC, bound⟩ := b K (hKS.trans hSU) hK m
  refine ⟨C, B, hC, fun n x hx => ?_⟩
  exact (congrArg norm (within_eq_extension hU (hg n) hS hSU (h n) m (hKS hx))).le.trans
    (bound n x hx)

variable [FiniteDimensional ℝ E] [CompleteSpace F]

/-- Smoothness, termwise differentiation and uniform convergence of all derivatives
on compact subsets of a parameter set admitting unique differentials. -/
theorem smooth_series_restrict (b : DerivativeBoundsOn g U) (hU : IsOpen U)
    (hg : ∀ n, ContDiffOn ℝ ∞ (g n) U) (hS : UniqueDiffOn ℝ S) (hSU : S ⊆ U)
    (h : ∀ n, EqOn (f n) (g n) S) :
    ContDiffOn ℝ ∞ (fun x => ∑' n, f n x) S ∧
    (∀ m : ℕ, EqOn (iteratedFDerivWithin ℝ m (fun x => ∑' n, f n x) S)
      (fun x => ∑' n, iteratedFDerivWithin ℝ m (f n) S x) S) ∧
    ∀ K ⊆ S, IsCompact K → ∀ m : ℕ, TendstoUniformlyOn
      (fun N x => ∑ n ∈ Finset.range N, iteratedFDerivWithin ℝ m (f n) S x)
      (iteratedFDerivWithin ℝ m (fun x => ∑' n, f n x) S) atTop K := by
  have hsmooth := b.contDiffOn_tsum hU hg
  have hsum : EqOn (fun x => ∑' n, f n x) (fun x => ∑' n, g n x) S :=
    fun _ hx => tsum_congr fun n => h n hx
  have hd (m : ℕ) : EqOn (iteratedFDerivWithin ℝ m (fun x => ∑' n, f n x) S)
      (fun x => ∑' n, iteratedFDerivWithin ℝ m (f n) S x) S := by
    intro x hx
    rw [within_eq_extension hU hsmooth hS hSU hsum m hx, b.iteratedFDeriv_tsum hU hg m (hSU hx)]
    exact tsum_congr fun n => (within_eq_extension hU (hg n) hS hSU (h n) m hx).symm
  refine ⟨hsmooth.congr_mono (fun _ hx => hsum hx) hSU, hd, ?_⟩
  intro K hKS hK m
  exact (b.restrict_factorial hU hg hS hSU h hKS hK m).tendstoUniformlyOn.congr_right
    ((hd m).symm.mono hKS)

end GlobalResolutions.NormalSeries.DerivativeBoundsOn
