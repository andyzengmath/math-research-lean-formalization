module

public import GlobalResolutions.BarSimplexSeries

@[expose] public section

/-!
# Full coboundary and convolution at arbitrary simplices

Evaluate on the actual pullbacks, including on a simplex with repeated
vertices. Each Taylor product keeps its Alexander–Whitney sign.
-/

open CategoryTheory
open scoped Simplicial
open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar.SimplexMap

variable {p q k r : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (σ : SimplexMap p q) (m : Fin k → ℤ) (f : Input k → Forms E A p) (x : E)

theorem map_top_simplex :
    (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv σ)).app _ (Face.top q) = σ :=
  SSet.stdSimplex.ext _ _ (fun _ => rfl)

theorem faceSeries_map (τ : SimplexMap q r) :
    (faceSeries m f x).val r ((SSet.stdSimplex.map (SSet.stdSimplex.objEquiv σ)).app _ τ) =
      (faceSeries m (fun i => σ.pull (f i)) x).val r τ :=
  σ.faceSeries_comp m f x τ

theorem full_faceSeries_val :
    (Raw.full (faceSeries m f x)).val q σ = fullFaces m (fun i => σ.pull (f i)) x := by
  rw [fullFaces_eq]
  conv_lhs => rw [← σ.map_top_simplex]
  cases q with
  | zero => rfl
  | succ q => simp only [Raw.full, ← SSet.δ_naturality_apply, σ.faceSeries_map]

theorem taylorProduct_val (a : Fin (k + 1)) :
    (taylorProduct m f x a).val q σ =
      (taylorProduct m (fun i => σ.pull (f i)) x a).val q (Face.top q) := by
  conv_lhs => rw [← σ.map_top_simplex]
  simp only [taylorProduct, Raw.Cochain.smul_val, Raw.signedProduct, frontSeries, backSeries,
    Prism.cochainProduct, Prism.slice_naturality, σ.faceSeries_map]

theorem targetCochain_val :
    (targetCochain m f x).val q σ = outputSum m (fun i => σ.pull (f i)) x := by
  rw [targetCochain, Raw.Cochain.add_val, Raw.Cochain.sum_val, full_faceSeries_val,
    outputSum_eq, fullFaces_eq]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun a _ => σ.taylorProduct_val m f x a)

theorem outputSum_pull_zero (hσ : ¬ StrictMono σ) :
    outputSum m (fun i => σ.pull (f i)) x = 0 := by
  rw [← σ.targetCochain_val]
  exact σ.normalized_zero hσ (targetCochain_normalized m f x)

end GlobalResolutions.Kernel.Bar.SimplexMap
