module

public import GlobalResolutions.ImageEndpoints

@[expose] public section

/-!
# Frame independence on the original simplex

At the identity simplex, the two cochain equalities compare the
actual insertion series. The object includes its identity in dimension one.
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

/-- The coordinate projector supplies the edge correction in each object series. -/
theorem object_series_eq (a : Fin (k + 1)) :
    C' a 0 (x, vertex 0) ![] *
        ((if p = 1 then projector obj (coord' a) else 0) +
          series (Fin.elim0 : Fin 0 → ℤ) (fun _ => transform m f C' D' (.inl a)) x) *
        D' a 0 (x, vertex (Fin.last p)) ![] =
      C a 0 (x, vertex 0) ![] *
        ((if p = 1 then projector obj (coord a) else 0) +
          series (Fin.elim0 : Fin 0 → ℤ) (fun _ => transform m f C D (.inl a)) x) *
        D a 0 (x, vertex (Fin.last p)) ![] := by
  simpa only [objectCochain, Raw.Cochain.add_val, projectorEdge, objectFaceSeries,
    faceSeries_top, Face.top_apply] using F.object_eq F' h hs hp ha hflat a p (Face.top p)

/-- For a nonempty word the Taylor value has no edge correction. -/
theorem series_eq (hk : 0 < k) :
    C' (Fin.last k) 0 (x, vertex 0) ![] * series m (transform m f C' D') x *
        D' 0 0 (x, vertex (Fin.last p)) ![] =
      C (Fin.last k) 0 (x, vertex 0) ![] * series m (transform m f C D) x *
        D 0 0 (x, vertex (Fin.last p)) ![] := by
  simpa only [faceSeries_top, Face.top_apply] using
    F.taylor_eq F' h hs hp ha hflat hk p (Face.top p)

end GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame
