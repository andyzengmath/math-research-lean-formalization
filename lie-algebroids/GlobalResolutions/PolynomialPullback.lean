module

public import GlobalResolutions.BarycentricMap
public import GlobalResolutions.PolynomialFaces

@[expose] public section

/-!
# Pullback of polynomial forms along vertex maps

The barycentric linear map acts on the base point and on each vector
of the alternating field. It sends tangent vectors of the source face
to tangent vectors of the target face, so pullback descends to the traces.
-/

noncomputable section

namespace GlobalResolutions.Poly

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {S : Finset ι} {T : Finset κ} {U : Finset τ} {p : ℕ}

namespace Ambient

/-- Pullback of ambient polynomial forms along the linear extension of a vertex map. -/
def pullLinear (f : ι → κ) (p : ℕ) : Ambient κ p →ₗ[ℝ] Ambient ι p where
  toFun := pull (bary f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullLinear_apply (f : ι → κ) (α : Ambient κ p) (x : ι → ℝ) (v : Fin p → ι → ℝ) :
    (pullLinear f p α).val x v = α.val (bary f x) (bary f ∘ v) :=
  pull_apply _ _ _ _

@[simp] theorem pullLinear_id (α : Ambient ι p) : pullLinear id p α = α := by
  apply Subtype.ext
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [pullLinear_apply, Function.comp_def, bary_id_apply]

theorem pullLinear_comp (f : ι → κ) (g : κ → τ) (α : Ambient τ p) :
    pullLinear (g ∘ f) p α = pullLinear f p (pullLinear g p α) := by
  apply Subtype.ext
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [pullLinear_apply, pullLinear_apply, pullLinear_apply, bary_comp_apply]
  exact congrArg (α.val _) (funext fun i => bary_comp_apply f g (v i))

@[simp] theorem pullLinear_one (f : ι → κ) : pullLinear f 0 (one κ) = one ι := by
  apply Subtype.ext
  funext x
  exact ContinuousAlternatingMap.ext fun _ => rfl

theorem derivative_pullLinear (f : ι → κ) (α : Ambient κ p) :
    derivative ι p (pullLinear f p α) = pullLinear f (p + 1) (derivative κ p α) :=
  derivative_pull (bary f) α

end Ambient

theorem Vanishes.pullLinear {α : Ambient κ p} (hα : Vanishes T α.val)
    (f : ι → κ) (h : ∀ i ∈ S, f i ∈ T) : Vanishes S (Ambient.pullLinear f p α).val :=
  fun _ hx _ hv => hα _ (hx.bary f h) _ (fun i => (hv i).bary f h)

/-- Contravariant action of a vertex map carrying the source face into the target. -/
def facePull (f : ι → κ) (h : ∀ i ∈ S, f i ∈ T) (p : ℕ) :
    Form T p →ₗ[ℝ] Form S p :=
  (faceKernel T p).mapQ (faceKernel S p) (Ambient.pullLinear f p)
    (fun {_} hα => Vanishes.pullLinear hα f h)

@[simp] theorem facePull_trace (f : ι → κ) (h : ∀ i ∈ S, f i ∈ T) (α : Ambient κ p) :
    facePull f h p (trace T p α) = trace S p (Ambient.pullLinear f p α) := rfl

@[simp] theorem facePull_id (α : Form S p) :
    facePull (S := S) (T := S) id (fun _ hi => hi) p α = α := by
  obtain ⟨α, rfl⟩ := trace_surjective S p α
  rw [facePull_trace, Ambient.pullLinear_id]

theorem facePull_comp (f : ι → κ) (g : κ → τ) (hf : ∀ i ∈ S, f i ∈ T)
    (hg : ∀ j ∈ T, g j ∈ U) (α : Form U p) :
    facePull (S := S) (T := U) (g ∘ f) (fun i hi => hg _ (hf i hi)) p α =
      facePull f hf p (facePull g hg p α) := by
  obtain ⟨α, rfl⟩ := trace_surjective U p α
  simp only [facePull_trace, Ambient.pullLinear_comp]

/-- The extension of a vertex map away from the source face is immaterial. -/
theorem facePull_congr (f g : ι → κ) (hf : ∀ i ∈ S, f i ∈ T) (hg : ∀ i ∈ S, g i ∈ T)
    (h : ∀ i ∈ S, f i = g i) (α : Form T p) :
    facePull f hf p α = facePull g hg p α := by
  obtain ⟨α, rfl⟩ := trace_surjective T p α
  rw [facePull_trace, facePull_trace, trace_eq_iff]
  intro x hx v hv
  rw [Ambient.pullLinear_apply, Ambient.pullLinear_apply, bary_congr f g h hx.2]
  exact congrArg (α.val _) (funext fun i => bary_congr f g h (hv i).2)

theorem restrict_facePull {S' : Finset ι} (h : S' ⊆ S) (f : ι → κ)
    (hf : ∀ i ∈ S, f i ∈ T) (α : Form T p) :
    restrict h p (facePull f hf p α) =
      facePull (S := S') f (fun i hi => hf i (h hi)) p α := by
  obtain ⟨α, rfl⟩ := trace_surjective T p α
  rfl

theorem facePull_restrict {T' : Finset κ} (f : ι → κ) (hf : ∀ i ∈ S, f i ∈ T)
    (h : T ⊆ T') (α : Form T' p) :
    facePull f hf p (restrict h p α) =
      facePull (S := S) f (fun i hi => h (hf i hi)) p α := by
  obtain ⟨α, rfl⟩ := trace_surjective T' p α
  rfl

end GlobalResolutions.Poly
