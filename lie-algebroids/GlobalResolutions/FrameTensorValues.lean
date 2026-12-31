module

public import GlobalResolutions.FrameTensorMap
public import GlobalResolutions.ImageIntrinsic

@[expose] public section

/-!
# Comparing the object and Taylor maps on tensor fibers
-/

open Set CategoryTheory GlobalResolutions.Kernel.Twist
open scoped Matrix.Norms.Operator Simplicial

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

open GradedIndex FrameChange

section

variable {p k : ℕ} {G E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n d : Fin (k + 1) → G → ℕ} {S : Set E} {x : E}
    {P : ∀ j g, E × Times p → Matrix (Fin (n j g)) (Fin (n j g)) ℝ}
    [Fintype G] [DecidableEq G]
    (F : GradedFrame (S ×ˢ ordered p) P d)

/-- The structure forms include the relative derivative of the graded columns. -/
def GradedFrame.compress (m : Fin k → ℤ)
    (f : Input k → Forms E (Matrix (GradedIndex n d) (GradedIndex n d) ℝ) p) :
    Input k → Forms E (Matrix (GradedIndex n d) (GradedIndex n d) ℝ) p :=
  transform m f (fun j => asForm (F.columns j)) (fun j => asForm (F.rows j))

end

namespace GradedSplit

variable {k : ℕ} {G A : Type*} [CommRing A]
    {M : Fin (k + 1) → G → Type*} [∀ j g, AddCommGroup (M j g)] [∀ j g, Module A (M j g)]
    {p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype G] [DecidableEq G] {ev : E × Times p → A →+* ℝ}
    {d : Fin (k + 1) → G → ℕ} {S : Set E} {x : E}
    (Q : GradedSplit A M) (F : GradedFrame (S ×ˢ ordered p) (Q.evaluated ev) d)
    (δ : G → ℤ) (hx : x ∈ S)
    {T : Set E} (H : GradedFrame (T ×ˢ ordered p) (Q.evaluated ev) d) (hy : x ∈ T)
    {m : Fin k → ℤ} {f : Input k → Forms E (Matrix (GradedIndex Q.n d) (GradedIndex Q.n d) ℝ) p}
    (h : FramedAt (obj Q.n d) (grade Q.n d δ) freeLabel m f x)
    (hs : ∀ i, SmoothSliceAt (f i) x)
    (ha : PreservesImage (fun j => asForm (gradedProjection (Q.evaluated ev) d j)) f x)
    (hflat : FlatOnImage (fun j => asForm (gradedProjection (Q.evaluated ev) d j)) f x)

include h hs ha hflat

/-- The object maps agree on the tensor fibers, including the identity term on edges. -/
theorem object_tensorMap_eq (a : Fin (k + 1)) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    Q.tensorMap H δ hy a a ⟨vertex (σ 0), vertex_mem_ordered _⟩
      ⟨vertex (σ (Fin.last q)), vertex_mem_ordered _⟩
      ((objectCochain (obj Q.n d) frameLabel (H.compress m f) x a).val q σ) =
    Q.tensorMap F δ hx a a ⟨vertex (σ 0), vertex_mem_ordered _⟩
      ⟨vertex (σ (Fin.last q)), vertex_mem_ordered _⟩
      ((objectCochain (obj Q.n d) frameLabel (F.compress m f) x a).val q σ) :=
  Q.tensorMap_congr F δ hx H hy a a _ _
    ((F.imageFrame δ hx).object_map_eq (H.imageFrame δ hy) h hs
      (fun _ => asForm_zeroFormAt _ _) ha hflat a q σ)

/-- A positive-arity Taylor map goes from the initial object's fiber at the last
vertex to the final object's fiber at the first vertex. -/
theorem taylor_tensorMap_eq (hk : 0 < k) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    Q.tensorMap H δ hy (Fin.last k) 0 ⟨vertex (σ 0), vertex_mem_ordered _⟩
      ⟨vertex (σ (Fin.last q)), vertex_mem_ordered _⟩ ((faceSeries m (H.compress m f) x).val q σ) =
    Q.tensorMap F δ hx (Fin.last k) 0 ⟨vertex (σ 0), vertex_mem_ordered _⟩
      ⟨vertex (σ (Fin.last q)), vertex_mem_ordered _⟩ ((faceSeries m (F.compress m f) x).val q σ) :=
  Q.tensorMap_congr F δ hx H hy (Fin.last k) 0 _ _
    ((F.imageFrame δ hx).taylor_map_eq (H.imageFrame δ hy) h hs
      (fun _ => asForm_zeroFormAt _ _) ha hflat hk q σ)

end GradedSplit

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
