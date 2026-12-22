module

public import GlobalResolutions.DerivativeProducts
public import GlobalResolutions.SeriesRestriction

@[expose] public section

/-!
# Products of restricted kernel series

On a corner chart the differentiated double series and its limit are both
restrictions of the corresponding expressions on an open neighborhood.
-/

open Filter Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.NormalSeries.DerivativeBoundsOn

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {S U : Set E} {f g u v : ℕ → E → A}

/-- Common smooth extensions transfer the double-series estimates, termwise differentiation
and uniform convergence of all derivatives to a parameter set with unique differentials. -/
theorem product_series_restrict (bf : DerivativeBoundsOn f U) (bg : DerivativeBoundsOn g U)
    (hU : IsOpen U) (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U) (hg : ∀ n, ContDiffOn ℝ ∞ (g n) U)
    (hS : UniqueDiffOn ℝ S) (hSU : S ⊆ U)
    (hu : ∀ n, EqOn (u n) (f n) S) (hv : ∀ n, EqOn (v n) (g n) S) :
    (∀ K ⊆ S, IsCompact K → ∀ m : ℕ, Summable fun p : ℕ × ℕ => ⨆ x : K,
      ‖iteratedFDerivWithin ℝ m (fun y => u p.1 y * v p.2 y) S x‖) ∧
    (∀ m : ℕ, EqOn (iteratedFDerivWithin ℝ m (fun x => (∑' n, u n x) * ∑' n, v n x) S)
      (fun x => ∑' p : ℕ × ℕ, iteratedFDerivWithin ℝ m (fun y => u p.1 y * v p.2 y) S x) S) ∧
    ∀ K ⊆ S, IsCompact K → ∀ m : ℕ, TendstoUniformlyOn
      (fun t : Finset (ℕ × ℕ) => fun x => ∑ p ∈ t,
        iteratedFDerivWithin ℝ m (fun y => u p.1 y * v p.2 y) S x)
      (iteratedFDerivWithin ℝ m (fun x => (∑' n, u n x) * ∑' n, v n x) S) atTop K := by
  have term (m : ℕ) (p : ℕ × ℕ) :=
    within_eq_extension (u := fun x => u p.1 x * v p.2 x) hU ((hf p.1).mul (hg p.2)) hS hSU
      (fun _ hx => congrArg₂ (· * ·) (hu p.1 hx) (hv p.2 hx)) m
  have total (m : ℕ) :=
    within_eq_extension (u := fun x => (∑' n, u n x) * ∑' n, v n x) hU
      ((bf.contDiffOn_tsum hU hf).mul (bg.contDiffOn_tsum hU hg)) hS hSU
      (fun _ hx => congrArg₂ (· * ·) (tsum_congr fun n => hu n hx)
        (tsum_congr fun n => hv n hx)) m
  refine ⟨?_, ?_, ?_⟩
  · intro K hKS hK m
    refine (bf.summable_sup_norm_iteratedFDeriv_mul bg hU hf hg (hKS.trans hSU) hK m).congr ?_
    exact fun p => iSup_congr fun x : K => congrArg norm (term m p (hKS x.property)).symm
  · intro m x hx
    rw [total m hx, bf.iteratedFDeriv_tsum_mul bg hU hf hg m (hSU hx)]
    exact tsum_congr fun p => (term m p hx).symm
  · intro K hKS hK m
    have hlim := bf.tendstoUniformlyOn_iteratedFDeriv_mul bg hU hf hg (hKS.trans hSU) hK m
    refine (hlim.congr_right ((total m).symm.mono hKS)).congr (Eventually.of_forall ?_)
    exact fun _ _ hx => Finset.sum_congr rfl fun p _ => (term m p (hKS hx)).symm

end GlobalResolutions.NormalSeries.DerivativeBoundsOn
