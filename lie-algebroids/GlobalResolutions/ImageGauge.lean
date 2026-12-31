module

public import GlobalResolutions.ImageChange
public import GlobalResolutions.ImageCurvature
public import GlobalResolutions.GaugeLaw

@[expose] public section

/-!
# Endpoint formulas on a moving summand

The change between the two frames of a fixed projected word satisfies
both transformation laws. The ambient word need only be flat on the image.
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
    (h : FramedAt obj grade path m f x)
    (hs : ∀ i, SmoothSliceAt (f i) x)
    (hp : ∀ j, ZeroFormAt (P j) x)
    (ha : PreservesImage P f x)
    (hflat : FlatOnImage P f x)

include F F' h hs hp ha hflat

/-- The coordinate formula for an object on every simplex operator. -/
theorem object_gauge (a : Fin (k + 1)) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    (objectCochain obj coord' (transform m f C' D') x a).val q σ =
      transition D' C a 0 (x, vertex (σ 0)) ![] *
        (objectCochain obj coord (transform m f C D) x a).val q σ *
          transition D C' a 0 (x, vertex (σ (Fin.last q))) ![] := by
  have hg := F.transition_function F'
  have hu := F'.transition_function F
  exact gauge_object_of_flat (F.framed h) (F.smooth hs) (F.flat h hs hp ha hflat)
    hg.smooth hg.zero hg.support hu.smooth hu.zero hu.support
    (F.transition_inverse F') (F'.transition_inverse F)
    (F.change_object F') (F.change_arrow F') a q σ

/-- The transition at the source acts on the right at the last vertex. -/
theorem taylor_gauge (hk : 0 < k) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    (faceSeries m (transform m f C' D') x).val q σ =
      transition D' C (Fin.last k) 0 (x, vertex (σ 0)) ![] *
        (faceSeries m (transform m f C D) x).val q σ *
          transition D C' 0 0 (x, vertex (σ (Fin.last q))) ![] := by
  have hg := F.transition_function F'
  have hu := F'.transition_function F
  exact gauge_taylor_of_flat (F.framed h) (F.smooth hs) (F.flat h hs hp ha hflat)
    hg.smooth hg.zero hg.support hu.smooth hu.zero hu.support
    (F.transition_inverse F') (F'.transition_inverse F)
    (F.change_object F') (F.change_arrow F') hk q σ

end GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame
