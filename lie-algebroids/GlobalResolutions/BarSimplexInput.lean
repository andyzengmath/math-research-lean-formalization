module

public import GlobalResolutions.BarSimplexReplace

@[expose] public section

/-!
# Source operations at an arbitrary simplex

The Hom and composition sums agree with their normalized cochains.
On degenerate pullbacks all the local operations vanish separately
after integration, including the curvature term before imposing flatness.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar.SimplexMap

open Change

variable {p q k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (σ : SimplexMap p q) (m : Fin k → ℤ) (f : Input k → Forms E A p) (x : E)

theorem compositionCochain_val :
    (compositionCochain m f x).val q σ = compositionTerms m (fun i => σ.pull (f i)) x := by
  rw [compositionCochain, Raw.Cochain.sum_val, compositionTerms]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only [compositionTerm]
  rw [Raw.Cochain.smul_val, faceSeries_val, koszul_smul_real]
  congr 1
  refine σ.series_pull_replace f (mapPair (k := k) a) _ ?_
  intro b t _
  rw [σ.pull_product]

theorem compositionTerms_pull_zero (hσ : ¬ StrictMono σ) :
    compositionTerms m (fun i => σ.pull (f i)) x = 0 := by
  rw [← σ.compositionCochain_val]
  exact σ.normalized_zero hσ (compositionCochain_normalized m f x)

theorem series_pull_zero_of_repeat (hσ : ¬ StrictMono σ) :
    series m (fun i => σ.pull (f i)) x = 0 :=
  (σ.faceSeries_val m f x).symm.trans (σ.normalized_zero hσ (faceSeries_normalized m f x))

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}

theorem homCochain_val (hf : ∀ a, SmoothForms P (f (.inr a))) (hx : x ∈ P) :
    (homCochain m f x).val q σ = homTerms m (fun i => σ.pull (f i)) x := by
  rw [homCochain, Raw.Cochain.sum_val, homTerms]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Raw.Cochain.smul_val, faceSeries_val, koszul_smul_real, homTerm]
  congr 1
  refine σ.series_pull_replace f (dMap a) _ ?_
  intro b t ht
  exact σ.pull_homDifferential (m a) _ _ (hf a) hx b ht

theorem homTerms_pull_zero (hσ : ¬ StrictMono σ)
    (hf : ∀ a, SmoothForms P (f (.inr a))) (hx : x ∈ P) :
    homTerms m (fun i => σ.pull (f i)) x = 0 := by
  rw [← σ.homCochain_val m f hf hx]
  exact σ.normalized_zero hσ (homCochain_normalized m f x)

theorem curvatureTerms_pull_zero (hσ : ¬ StrictMono σ)
    (hf : ∀ a, SmoothForms P (f (.inl a))) (hx : x ∈ P) :
    curvatureTerms m (fun i => σ.pull (f i)) x = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  have he (b) (t : Times q) (ht : t ∈ ordered q) := σ.pull_curvature (hf a) hx b ht
  rw [curvatureTerm, ← σ.series_pull_replace f (dStruct a) _ he,
    σ.series_pull_zero_of_repeat _ _ _ hσ, smul_zero]

theorem total_pull_zero (hσ : ¬ StrictMono σ)
    (hf : ∀ i, SmoothForms P (f i)) (hx : x ∈ P) (o : Operation) :
    o.total m (fun i => σ.pull (f i)) x = 0 := by
  refine Finset.sum_eq_zero fun c _ => ?_
  have he (b) (t : Times q) (ht : t ∈ ordered q) :
      σ.pull (o.value m f c) b (x, t) =
        o.value m (fun i => σ.pull (f i)) c b (x, t) := by
    cases o with
    | unary => exact σ.pull_differential (hf _) hx b ht
    | binary => rw [Operation.value, Operation.value, pull_product]
  rw [Operation.inputs, ← σ.series_pull_replace f c _ he,
    σ.series_pull_zero_of_repeat _ _ _ hσ, smul_zero]

theorem inputSum_pull_zero (hσ : ¬ StrictMono σ)
    (hf : ∀ i, SmoothForms P (f i)) (hx : x ∈ P) :
    inputSum m (fun i => σ.pull (f i)) x = 0 := by
  rw [inputSum, σ.total_pull_zero m f hσ hf hx, σ.total_pull_zero m f hσ hf hx,
    add_zero, neg_zero]

end GlobalResolutions.Kernel.Bar.SimplexMap
