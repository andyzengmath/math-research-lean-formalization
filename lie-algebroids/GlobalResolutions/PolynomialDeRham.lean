module

public import GlobalResolutions.FaceDerivative
public import GlobalResolutions.PolynomialPullback
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex

@[expose] public section

/-!
# Polynomial de Rham complexes of affine faces

Forms are traces on the affine span. Differentiation descends because
directional derivatives in tangent directions stay on the face. A map
of vertex sets induces pullback in all degrees.
-/

open CategoryTheory

noncomputable section

namespace GlobalResolutions.Poly

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  {S : Finset ι} {T : Finset κ} {U : Finset τ} {p : ℕ}

def faceD (S : Finset ι) (p : ℕ) : Form S p →ₗ[ℝ] Form S (p + 1) :=
  (faceKernel S p).mapQ (faceKernel S (p + 1)) (Ambient.derivative ι p)
    fun {α} h => Vanishes.extDeriv h (Ambient.smooth α)

@[simp] theorem faceD_trace (S : Finset ι) (α : Ambient ι p) :
    faceD S p (trace S p α) = trace S (p + 1) (Ambient.derivative ι p α) := rfl

@[simp] theorem faceD_faceD (α : Form S p) : faceD S (p + 1) (faceD S p α) = 0 := by
  obtain ⟨α, rfl⟩ := trace_surjective S p α
  rw [faceD_trace, faceD_trace, Ambient.derivative_derivative, map_zero]

theorem faceD_restrict {S' : Finset ι} (h : S' ⊆ S) (α : Form S p) :
    faceD S' p (restrict h p α) = restrict h (p + 1) (faceD S p α) := by
  obtain ⟨α, rfl⟩ := trace_surjective S p α
  rfl

theorem faceD_pull (f : ι → κ) (h : ∀ i ∈ S, f i ∈ T) (α : Form T p) :
    faceD S p (facePull f h p α) = facePull f h (p + 1) (faceD T p α) := by
  obtain ⟨α, rfl⟩ := trace_surjective T p α
  rw [facePull_trace, faceD_trace, Ambient.derivative_pullLinear, faceD_trace, facePull_trace]

/-- Polynomial forms in nonnegative exterior degrees. -/
def deRham (S : Finset ι) : CochainComplex (ModuleCat.{0} ℝ) ℕ :=
  CochainComplex.of (fun p => ModuleCat.of ℝ (Form S p))
    (fun p => ModuleCat.ofHom (faceD S p)) fun p => by
      apply ConcreteCategory.hom_ext
      intro α
      exact faceD_faceD α

theorem deRham_d (S : Finset ι) (p : ℕ) :
    (deRham S).d p (p + 1) = ModuleCat.ofHom (faceD S p) :=
  CochainComplex.of_d (fun p => ModuleCat.of ℝ (Form S p))
    (fun p => ModuleCat.ofHom (faceD S p)) p

/-- Pullback includes arbitrary repetitions and omissions of vertices. -/
def deRhamPull (f : ι → κ) (h : ∀ i ∈ S, f i ∈ T) : deRham T ⟶ deRham S :=
  CochainComplex.ofHom (fun p => ModuleCat.ofHom (facePull f h p)) fun p => by
    rw [deRham_d, deRham_d]
    apply ConcreteCategory.hom_ext
    intro α
    exact (faceD_pull f h α).symm

@[simp] theorem deRhamPull_id (S : Finset ι) :
    deRhamPull (S := S) (T := S) id (fun _ hi => hi) = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro p
  apply ConcreteCategory.hom_ext
  intro α
  exact facePull_id α

theorem deRhamPull_comp (f : ι → κ) (g : κ → τ)
    (hf : ∀ i ∈ S, f i ∈ T) (hg : ∀ j ∈ T, g j ∈ U) :
    deRhamPull (S := S) (T := U) (g ∘ f) (fun i hi => hg _ (hf i hi)) =
      deRhamPull g hg ≫ deRhamPull f hf := by
  apply HomologicalComplex.hom_ext
  intro p
  apply ConcreteCategory.hom_ext
  intro α
  exact facePull_comp f g hf hg α

/-- The degree-zero cycle that defines constant extension. -/
def constantOne (S : Finset ι) : (deRham S).X 0 := trace S 0 (Ambient.one ι)

@[simp] theorem constantOne_closed (S : Finset ι) :
    (deRham S).d 0 1 (constantOne S) = 0 := by
  erw [deRham_d S 0]
  change faceD S 0 (trace S 0 (Ambient.one ι)) = 0
  rw [faceD_trace, Ambient.derivative_one, map_zero]

@[simp] theorem deRhamPull_constantOne (f : ι → κ) (h : ∀ i ∈ S, f i ∈ T) :
    (deRhamPull f h).f 0 (constantOne T) = constantOne S := by
  change facePull f h 0 (trace T 0 (Ambient.one κ)) = trace S 0 (Ambient.one ι)
  rw [facePull_trace, Ambient.pullLinear_one]

end GlobalResolutions.Poly
