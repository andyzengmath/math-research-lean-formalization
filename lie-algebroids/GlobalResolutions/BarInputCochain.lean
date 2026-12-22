module

public import GlobalResolutions.BarAlgebraInput
public import GlobalResolutions.BarFaceSeries
public import GlobalResolutions.BarFaceCurvature
public import GlobalResolutions.BarFaceNormalized
public import GlobalResolutions.BarInputCochainSum

@[expose] public section

/-!
# Hom differentials and adjacent compositions on all faces

Replace one slot by the Hom differential or two consecutive slots by
their product before restricting the Taylor inputs. At each face the
resulting sum agrees with making the replacements after restriction.
For a differentiated slot the comparison only uses the closed face.
-/

open CategoryTheory
open scoped Simplicial
open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Raw (Cochain)

noncomputable section

namespace GlobalResolutions.Kernel.Bar

open Change

variable {k p q : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Input k → Forms E A p) (x : E)

/-- The signed Taylor cochains with a single differentiated morphism. -/
def homCochain : Cochain (Δ[p] : SSet.{0}) A :=
  ∑ a : Fin k, koszul (beforeDegree m (1 + a.val) + a.val) •
    faceSeries ((dMap a).degrees m (m a + 1)) ((dMap a).replace f
      (homDifferential (m a) (f (.inl a.succ)) (f (.inr a)) (f (.inl a.castSucc)))) x

/-- Compose the two adjacent morphisms in their original order. -/
def compositionCochain : Cochain (Δ[p] : SSet.{0}) A :=
  ∑ a : Fin (k - 1),
    let i : Fin k := ⟨a.val + 1, by omega⟩
    let j : Fin k := ⟨a.val, by omega⟩
    let c := mapPair (k := k) a
    koszul a.val • faceSeries (c.degrees m (m i + m j))
      (c.replace f (product (m i) (f (.inr i)) (f (.inr j)))) x

theorem homCochain_normalized : (homCochain m f x).Normalized := by
  unfold homCochain
  refine Cochain.Normalized.sum _ _ fun a _ => ?_
  exact (Face.onFaces_normalized _).zsmul _

theorem compositionCochain_normalized : (compositionCochain m f x).Normalized := by
  unfold compositionCochain
  refine Cochain.Normalized.sum _ _ fun a _ => ?_
  exact (Face.onFaces_normalized _).zsmul _

/-- At every unchanged position the label selects the original restricted form. -/
private theorem series_pull_replace (e : Face p q) {b : ℕ} (c : Change k b)
    (d : Fin c.arity → ℤ) {g : Forms E A p} {u : Forms E A q}
    (he : ∀ a t, t ∈ ordered q → e.pull g a (x, t) = u a (x, t)) :
    series d (fun i => e.pull (c.replace f g i)) x =
      series d (c.replace (fun i => e.pull (f i)) u) x := by
  apply series_congr
  intro i a t ht
  unfold Change.replace Pattern.replace
  cases origin c.1.total c.2 i with
  | none => exact he a t ht
  | some => rfl

theorem compositionCochain_apply (e : Face p q) :
    (compositionCochain m f x).val q e.simplex =
      compositionTerms m (fun i => e.pull (f i)) x := by
  rw [compositionCochain, Cochain.sum_val, compositionTerms]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only [compositionTerm]
  rw [Cochain.smul_val, faceSeries_apply, koszul_smul_real]
  congr 1
  refine series_pull_replace f x e (mapPair (k := k) a) _ ?_
  intro b t _
  rw [e.pull_product]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}

theorem homCochain_apply (hf : ∀ i, SmoothForms P (f i)) (hx : x ∈ P) (e : Face p q) :
    (homCochain m f x).val q e.simplex = homTerms m (fun i => e.pull (f i)) x := by
  rw [homCochain, Cochain.sum_val, homTerms]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Cochain.smul_val, faceSeries_apply, koszul_smul_real, homTerm]
  congr 1
  refine series_pull_replace f x e (dMap a) _ ?_
  intro b t ht
  exact e.pull_homDifferential (m a) _ _ (hf (.inr a)) hx b ht

end GlobalResolutions.Kernel.Bar
