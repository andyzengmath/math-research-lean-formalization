module

public import GlobalResolutions.ProductMajorant

@[expose] public section

/-!
# Regrouping two series with finite groups

A cut may separate two words inside their respective groups. Identify a
pair of individual terms with a pair of group indices and a pair in the
corresponding finite fibers. Absolute convergence justifies this reindexing.
-/

open Filter Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.NormalSeries

variable {I J : ℕ → Type*} {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] {P K : Set E}
    {f : (Σ n, I n) → E → A} {g : (Σ n, J n) → E → A}

/-- A common summable majorant for all pairs of terms at a given derivative order. -/
theorem pair_majorant (hP : UniqueDiffOn ℝ P) (hKP : K ⊆ P) (hK : IsCompact K)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) P) (hg : ∀ j, ContDiffOn ℝ ∞ (g j) P)
    (sf : ∀ j : ℕ, Summable fun i => ⨆ x : K, ‖iteratedFDerivWithin ℝ j (f i) P x‖)
    (sg : ∀ j : ℕ, Summable fun i => ⨆ x : K, ‖iteratedFDerivWithin ℝ j (g i) P x‖)
    (m : ℕ) :
    ∃ M : (Σ n, I n) × (Σ n, J n) → ℝ, Summable M ∧ 0 ≤ M ∧ ∀ p x, x ∈ K →
      ‖iteratedFDerivWithin ℝ m (fun y => f p.1 y * g p.2 y) P x‖ ≤ M p :=
  product_majorant hP hKP hf hg sf sg
    (fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _)
    (fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _)
    (fun m i => norm_derivative_le_sup (hf i) hP hKP hK m)
    (fun m i => norm_derivative_le_sup (hg i) hP hKP hK m) m

private def pairFibers (I J : ℕ → Type*) :
    (Σ p : ℕ × ℕ, I p.1 × J p.2) ≃ (Σ n, I n) × (Σ n, J n) where
  toFun p := (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
  invFun p := ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Differentiating the product of two finite groups and summing in both group indices
gives the full sum over individual pairs. -/
theorem regroup_pairs [∀ n, Fintype (I n)] [∀ n, Fintype (J n)] [CompleteSpace A]
    (hP : UniqueDiffOn ℝ P) {x : E} (hx : x ∈ P)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) P) (hg : ∀ j, ContDiffOn ℝ ∞ (g j) P)
    {u v : ℕ → E → A} (hu : ∀ n y, u n y = ∑ i, f ⟨n, i⟩ y)
    (hv : ∀ n y, v n y = ∑ i, g ⟨n, i⟩ y)
    (m : ℕ) (hs : Summable fun p : (Σ n, I n) × (Σ n, J n) =>
      iteratedFDerivWithin ℝ m (fun y => f p.1 y * g p.2 y) P x) :
    (∑' p : ℕ × ℕ, iteratedFDerivWithin ℝ m (fun y => u p.1 y * v p.2 y) P x) =
      ∑' p : (Σ n, I n) × (Σ n, J n),
        iteratedFDerivWithin ℝ m (fun y => f p.1 y * g p.2 y) P x := by
  let D (p : (Σ n, I n) × (Σ n, J n)) :=
    iteratedFDerivWithin ℝ m (fun y => f p.1 y * g p.2 y) P x
  let e := pairFibers I J
  have hs' : Summable (D ∘ e) := e.summable_iff.mpr hs
  refine Eq.trans ?_ (e.tsum_eq D)
  change _ = ∑' p, (D ∘ e) p
  rw [hs'.tsum_sigma]
  refine tsum_congr fun p => ?_
  let w (a : I p.1 × J p.2) (y : E) := f ⟨p.1, a.1⟩ y * g ⟨p.2, a.2⟩ y
  have he : (fun y => u p.1 y * v p.2 y) = fun y => ∑ a, w a y := by
    funext y
    rw [hu, hv, Finset.sum_mul_sum, Fintype.sum_prod_type]
  have hw (a) (_ : a ∈ Finset.univ) : ContDiffWithinAt ℝ m (w a) P x :=
    (((hf ⟨p.1, a.1⟩).mul (hg ⟨p.2, a.2⟩)) x hx).of_le (by simp)
  rw [he, tsum_fintype]
  exact iteratedFDerivWithin_fun_sum_apply hP hx hw

end GlobalResolutions.NormalSeries
