module

public import GlobalResolutions.FrameGradedFiber
public import GlobalResolutions.FrameGradedForms
public import GlobalResolutions.ImageMap

@[expose] public section

/-!
# Real linear maps between the actual endpoint fibers
-/

open Set
open scoped Matrix.Norms.Operator DirectSum TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

open GradedIndex

/-- Each endpoint uses the scalar action supplied by its own evaluation. -/
abbrev EvaluatedFiber {A G : Type*} [CommRing A] (χ : A →+* ℝ) (V : G → Type*)
    [∀ g, AddCommGroup (V g)] [∀ g, Module A (V g)] :=
  letI := χ.toAlgebra
  ⨁ g, ℝ ⊗[A] V g

namespace GradedSplit

variable {k : ℕ} {G A : Type*} [CommRing A]
    {M : Fin (k + 1) → G → Type*} [∀ j g, AddCommGroup (M j g)] [∀ j g, Module A (M j g)]
    {p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype G] [DecidableEq G] {ev : E × Times p → A →+* ℝ}
    {d : Fin (k + 1) → G → ℕ} {S : Set E} {x : E}
    (Q : GradedSplit A M) (F : GradedFrame (S ×ˢ ordered p) (Q.evaluated ev) d)
    (δ : G → ℤ) (hx : x ∈ S)

/-- Transport the restricted image map back to the two graded tensor fibers. -/
def tensorMap (a b : Fin (k + 1)) (s t : ordered p)
    (V : Matrix (GradedIndex Q.n d) (GradedIndex Q.n d) ℝ) :
    EvaluatedFiber (ev (x, t.val)) (M b) →ₗ[ℝ] EvaluatedFiber (ev (x, s.val)) (M a) :=
  (Q.fiberEquiv ev d a (x, s.val)).symm.toLinearMap.comp
    (((F.imageFrame δ hx).imageMap a b s t V).comp (Q.fiberEquiv ev d b (x, t.val)).toLinearMap)

theorem tensorMap_image (a b : Fin (k + 1)) (s t : ordered p)
    (V : Matrix (GradedIndex Q.n d) (GradedIndex Q.n d) ℝ)
    (w : EvaluatedFiber (ev (x, t.val)) (M b)) :
    Q.fiberEquiv ev d a (x, s.val) (Q.tensorMap F δ hx a b s t V w) =
      (F.imageFrame δ hx).imageMap a b s t V (Q.fiberEquiv ev d b (x, t.val) w) :=
  (Q.fiberEquiv ev d a (x, s.val)).apply_symm_apply _

theorem tensorMap_apply (a b : Fin (k + 1)) (s t : ordered p)
    (V : Matrix (GradedIndex Q.n d) (GradedIndex Q.n d) ℝ)
    (w : EvaluatedFiber (ev (x, t.val)) (M b)) :
    (Q.fiberEquiv ev d a (x, s.val) (Q.tensorMap F δ hx a b s t V w)).val =
      (F.columns a (x, s.val) * V * F.rows b (x, t.val)).mulVec
        (Q.fiberEquiv ev d b (x, t.val) w).val := by
  rw [tensorMap_image]
  rfl

theorem tensorMap_id (a : Fin (k + 1)) (s : ordered p) :
    Q.tensorMap F δ hx a a s s (projector (obj Q.n d) (frameLabel a)) = LinearMap.id := by
  apply LinearMap.ext
  intro w
  apply (Q.fiberEquiv ev d a (x, s.val)).injective
  rw [tensorMap_image, FrameChange.ImageFrame.imageMap_id]
  rfl

theorem tensorMap_comp (a b c : Fin (k + 1)) (s t u : ordered p)
    {V : Matrix (GradedIndex Q.n d) (GradedIndex Q.n d) ℝ}
    (hV : V ∈ matrixBlock (obj Q.n d) (frameLabel a) (frameLabel b))
    (W : Matrix (GradedIndex Q.n d) (GradedIndex Q.n d) ℝ) :
    (Q.tensorMap F δ hx a b s t V).comp (Q.tensorMap F δ hx b c t u W) =
      Q.tensorMap F δ hx a c s u (V * W) := by
  apply LinearMap.ext
  intro w
  apply (Q.fiberEquiv ev d a (x, s.val)).injective
  rw [LinearMap.comp_apply, tensorMap_image, tensorMap_image, tensorMap_image]
  exact LinearMap.congr_fun ((F.imageFrame δ hx).imageMap_comp a b c s t u hV W) _

/-- On overlaps, equality of the range maps suffices for equality on the tensor fibers. -/
theorem tensorMap_congr {T : Set E} (H : GradedFrame (T ×ˢ ordered p) (Q.evaluated ev) d)
    (hy : x ∈ T) (a b : Fin (k + 1)) (s t : ordered p)
    {V W : Matrix (GradedIndex Q.n d) (GradedIndex Q.n d) ℝ}
    (h : (H.imageFrame δ hy).imageMap a b s t W = (F.imageFrame δ hx).imageMap a b s t V) :
    Q.tensorMap H δ hy a b s t W = Q.tensorMap F δ hx a b s t V := by
  apply LinearMap.ext
  intro w
  apply (Q.fiberEquiv ev d a (x, s.val)).injective
  rw [tensorMap_image, tensorMap_image, h]

end GradedSplit

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
