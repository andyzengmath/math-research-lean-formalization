module

public import GlobalResolutions.FiberForm

@[expose] public section

/-!
# Pullback of alternating forms in tensor fibers

Reindex the two base variables and apply a linear map to each direction.
Evaluation commutes with pullback whenever the scalar evaluations do.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE.FiberForm

variable {A X Y T S G U V : Type*} [CommRing A] [AddCommGroup G] [Module A G]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} {χ : X → T → A →+* ℝ}

def pull (φ : Y → X) (τ : S → T) (L : V →ₗ[ℝ] U) (b : FiberForm χ G U k) :
    FiberForm (fun y s => χ (φ y) (τ s)) G V k :=
  fun y s => (b (φ y) (τ s)).compLinearMap L

theorem pull_apply (φ : Y → X) (τ : S → T) (L : V →ₗ[ℝ] U) (b : FiberForm χ G U k)
    (y : Y) (s : S) (v : Fin k → V) :
    pull φ τ L b y s v = b (φ y) (τ s) (L ∘ v) := rfl

theorem pull_id (b : FiberForm χ G U k) : pull id id LinearMap.id b = b :=
  funext fun x => funext fun t => (b x t).compLinearMap_id

theorem pull_comp {Z R W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (φ : Y → X) (τ : S → T) (L : V →ₗ[ℝ] U)
    (ψ : Z → Y) (υ : R → S) (K : W →ₗ[ℝ] V) (b : FiberForm χ G U k) :
    pull ψ υ K (pull φ τ L b) = pull (φ ∘ ψ) (τ ∘ υ) (L.comp K) b := rfl

variable {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

theorem evaluate_pull (χ : X → T → A →+* ℝ)
    (w : X → T → M →+ (U [⋀^Fin k]→L[ℝ] ℝ))
    (hw : ∀ x t (a : A) m v, w x t (a • m) v = χ x t a * w x t m v)
    (φ : Y → X) (τ : S → T) (L : V →ₗ[ℝ] U) (f : M →ₗ[A] N)
    (w' : Y → S → N →+ (V [⋀^Fin k]→L[ℝ] ℝ))
    (hw' : ∀ y s (a : A) n v, w' y s (a • n) v = χ (φ y) (τ s) a * w' y s n v)
    (h : ∀ m y s v, w' y s (f m) v = w (φ y) (τ s) m (L ∘ v)) (z : G ⊗[A] M) :
    evaluate (fun y s => χ (φ y) (τ s)) w' hw' (TensorProduct.map LinearMap.id f z) =
      pull φ τ L (evaluate χ w hw z) := by
  induction z using TensorProduct.inductionOn with
  | tmul g m =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    funext y s
    apply AlternatingMap.ext
    intro v
    rw [pull_apply, evaluate_tmul, evaluate_tmul, h]
  | add u v hu hv =>
    rw [map_add, evaluate_add, evaluate_add, hu, hv]
    funext y s
    exact (AlternatingMap.add_compLinearMap _ _ _).symm

end GlobalResolutions.Kernel.CE.FiberForm
