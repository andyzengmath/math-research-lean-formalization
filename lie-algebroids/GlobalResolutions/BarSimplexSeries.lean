module

public import GlobalResolutions.BarDegenerateSeries
public import GlobalResolutions.BarActualValues
public import GlobalResolutions.BarTargetCochain

@[expose] public section

/-!
# Degenerate Taylor integrals and the cochains on the standard simplex

The integral series and the zero extension agree on every simplex.
The equality with the series makes naturality a consequence of
functorial pullback of forms.
-/

open CategoryTheory
open scoped Simplicial Matrix.Norms.Operator
open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar.SimplexMap

/-- A normalized cochain vanishes on every noninjective vertex map. -/
theorem normalized_zero {p q : ℕ} {A : Type*} [Ring A] (σ : SimplexMap p q) (hσ : ¬ StrictMono σ)
    {c : Raw.Cochain (Δ[p] : SSet.{0}) A} (hc : c.Normalized) : c.val q σ = 0 := by
  have hd : σ ∈ (Δ[p] : SSet.{0}).degenerate q := by
    rwa [SSet.mem_degenerate_iff_notMem_nonDegenerate,
      SSet.stdSimplex.mem_nonDegenerate_iff_strictMono]
  cases q with
  | zero => simp at hd
  | succ q =>
    rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hd
    obtain ⟨i, t, rfl⟩ := hd
    exact hc q i t

variable {p q r d k l : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

section Cochains

variable (σ : SimplexMap p q) (m : Fin k → ℤ) (f : Input k → Forms E A p) (x : E)

/-- On every simplex the extension by zero is the series of the pulled-back forms. -/
theorem faceSeries_val :
    (faceSeries m f x).val q σ = series m (fun i => σ.pull (f i)) x := by
  by_cases hσ : StrictMono σ
  · let e : Face p q := ⟨OrderEmbedding.ofStrictMono σ hσ⟩
    have he : e.simplex = σ := SSet.stdSimplex.ext _ _ (fun _ => rfl)
    rw [← he, faceSeries_apply]
    simp only [pull_face]
  · cases q with
    | zero =>
      obtain ⟨i, _⟩ := σ.exists_collapsed hσ
      exact Fin.elim0 i
    | succ d =>
      rw [σ.series_pull_zero hσ m f x]
      simp only [faceSeries, Face.onFaces, dite_eq_right hσ]

theorem faceSeries_eq_taylor (τ : SimplexMap p (d + 1)) :
    (faceSeries m f x).val (d + 1) τ = taylor m (fun i => τ.pull (f i)) x :=
  τ.faceSeries_val m f x

theorem faceSeries_eq :
    faceSeries m f x =
      ⟨fun q (τ : SimplexMap p q) => series m (fun i => τ.pull (f i)) x⟩ := by
  ext q τ
  exact faceSeries_val τ m f x

theorem series_normalized :
    (⟨fun q (τ : SimplexMap p q) => series m (fun i => τ.pull (f i)) x⟩ :
      Raw.Cochain (Δ[p] : SSet.{0}) A).Normalized := by
  rw [← faceSeries_eq m f x]
  exact faceSeries_normalized _ _ _

theorem hasSum_faceSeries [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace A] {P : Set E}
    (hf : ∀ i, SmoothForms P (f i)) (hP : UniqueDiffOn ℝ P) (hx : x ∈ P) :
    HasSum (fun j => word m (fun i => σ.pull (f i)) j x) ((faceSeries m f x).val q σ) := by
  rw [faceSeries_val]
  exact (normal_series m (fun i => σ.pull (f i)) (fun i => (hf i).pullSimplex σ) hP).hasSum hx

theorem hasSum_expanded_faceSeries [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace A] {P : Set E}
    (hf : ∀ i, SmoothForms P (f i)) (hP : UniqueDiffOn ℝ P) (hx : x ∈ P) :
    HasSum (fun z => expanded m (fun i => σ.pull (f i)) z x) ((faceSeries m f x).val q σ) := by
  rw [faceSeries_val]
  exact (normal_expanded m (fun i => σ.pull (f i)) (fun i => (hf i).pullSimplex σ) hP).hasSum hx

theorem faceSeries_comp (τ : SimplexMap q r) :
    (faceSeries m f x).val r (σ.comp τ) =
      (faceSeries m (fun i => σ.pull (f i)) x).val r τ := by
  rw [faceSeries_val, faceSeries_val]
  simp only [pull_comp]

theorem pullback_faceSeries [Raw.Coeff A] :
    Raw.pullback A (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv σ)) (faceSeries m f x) =
      faceSeries m (fun i => σ.pull (f i)) x := by
  ext r τ
  exact σ.faceSeries_comp m f x τ

end Cochains

section Objects

variable {n : Type*} [Fintype n] [DecidableEq n]
    (obj : n → Fin (l + 1)) (path : Fin (k + 1) → Fin (l + 1))
    (f : Input k → Forms E (Matrix n n ℝ) p) (x : E) (a : Fin (k + 1))

/-- The identity on an edge in a common frame is the summand projector. -/
theorem objectCochain_val (σ : SimplexMap p q) :
    (objectCochain obj path f x a).val q σ =
      (if q = 1 then projector obj (path a) else 0) +
        series (Fin.elim0 : Fin 0 → ℤ) (fun _ => σ.pull (f (.inl a))) x := by
  rw [objectCochain, Raw.Cochain.add_val, objectFaceSeries, faceSeries_val]
  rfl

theorem objectCochain_val_degenerate (σ : SimplexMap p (d + 1)) (hσ : ¬ StrictMono σ) :
    (objectCochain obj path f x a).val (d + 1) σ =
      if d = 0 then projector obj (path a) else 0 := by
  rw [objectCochain_val, σ.series_pull_zero hσ (Fin.elim0 : Fin 0 → ℤ)
    (fun _ => f (.inl a)) x, add_zero]
  simp

theorem objectCochain_comp (σ : SimplexMap p q) (τ : SimplexMap q r) :
    (objectCochain obj path f x a).val r (σ.comp τ) =
      (objectCochain obj path (fun i => σ.pull (f i)) x a).val r τ := by
  rw [objectCochain_val, objectCochain_val]
  simp only [pull_comp]

/-- In a single-object frame this is the original object series, including on degeneracies. -/
theorem objectCochain_eq_objectValue [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (σ : SimplexMap p (d + 1)) (obj : n → Fin 1)
    (m : Fin 0 → ℤ) (f : Input 0 → Forms E (Matrix n n ℝ) p)
    (hf : ∀ i, SmoothForms P (f i)) (hx : x ∈ P) :
    (objectCochain obj id f x 0).val (d + 1) σ = objectValue m (fun i => σ.pull (f i)) x := by
  have hp : SmoothPositive P (fun i => σ.pull (f i)) :=
    smooth_positive (fun i => (hf i).pullSimplex σ)
  rw [objectCochain, Raw.Cochain.add_val, objectFaceSeries_zero m,
    faceSeries_eq_taylor, objectValue_eq m _ hp hx]
  simp [projectorEdge, projector_singleton]

end Objects

end GlobalResolutions.Kernel.Bar.SimplexMap
