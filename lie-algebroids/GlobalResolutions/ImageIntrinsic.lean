module

public import GlobalResolutions.ImageEndpoints
public import GlobalResolutions.ImageMap

@[expose] public section

/-!
# The object and Taylor maps on the image fibers

The ranges at the endpoints depend on the chosen projection and
the simplex operator. The coordinate summands can change.
-/

open CategoryTheory
open scoped Simplicial Matrix.Norms.Operator
open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame

variable {p k l : ℕ} {n E : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {x : E}
    {path coord : Fin (k + 1) → Fin (l + 1)} {m : Fin k → ℤ}
    {f : Input k → Forms E (Matrix n n ℝ) p}
    {P C D : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    {coord' : Fin (k + 1) → Fin (l + 1)}
    {C' D' : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    (F : ImageFrame obj grade path coord P C D x)
    (F' : ImageFrame obj grade path coord' P C' D' x)

/-- Equality of the ambient matrices gives equality on the actual image fibers. -/
theorem imageMap_congr (a b : Fin (k + 1)) (s t : ordered p) {V W : Matrix n n ℝ}
    (he : C' a 0 (x, s.val) ![] * W * D' b 0 (x, t.val) ![] =
      C a 0 (x, s.val) ![] * V * D b 0 (x, t.val) ![]) :
    F'.imageMap a b s t W = F.imageMap a b s t V := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  rw [imageMap_apply, imageMap_apply, he]

variable
    (h : FramedAt obj grade path m f x)
    (hs : ∀ i, SmoothSliceAt (f i) x)
    (hp : ∀ j, ZeroFormAt (P j) x)
    (ha : PreservesImage P f x)
    (hflat : FlatOnImage P f x)

include h hs hp ha hflat

/-- Frame independence of the object map from the last image to the first. -/
theorem object_map_eq (a : Fin (k + 1)) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    F'.imageMap a a ⟨vertex (σ 0), vertex_mem_ordered _⟩
        ⟨vertex (σ (Fin.last q)), vertex_mem_ordered _⟩
        ((objectCochain obj coord' (transform m f C' D') x a).val q σ) =
      F.imageMap a a ⟨vertex (σ 0), vertex_mem_ordered _⟩
        ⟨vertex (σ (Fin.last q)), vertex_mem_ordered _⟩
        ((objectCochain obj coord (transform m f C D) x a).val q σ) :=
  F.imageMap_congr F' a a _ _ (F.object_eq F' h hs hp ha hflat a q σ)

/-- Frame independence of the Taylor map on the two image fibers. -/
theorem taylor_map_eq (hk : 0 < k) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    F'.imageMap (Fin.last k) 0 ⟨vertex (σ 0), vertex_mem_ordered _⟩
        ⟨vertex (σ (Fin.last q)), vertex_mem_ordered _⟩
        ((faceSeries m (transform m f C' D') x).val q σ) =
      F.imageMap (Fin.last k) 0 ⟨vertex (σ 0), vertex_mem_ordered _⟩
        ⟨vertex (σ (Fin.last q)), vertex_mem_ordered _⟩
        ((faceSeries m (transform m f C D) x).val q σ) :=
  F.imageMap_congr F' (Fin.last k) 0 _ _ (F.taylor_eq F' h hs hp ha hflat hk q σ)

end GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame
