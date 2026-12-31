module

public import GlobalResolutions.GaugeFlat

@[expose] public section

/-!
# Endpoint formulas from one flat presentation

The cochain formulas allow arbitrary representatives of the transformed
forms off the simplex. The series formulas use the explicit transformation.
-/

open CategoryTheory
open scoped Simplicial Matrix.Norms.Operator
open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar.FrameChange

variable {p k l : ℕ} {n E : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {x : E}
    {path path' : Fin (k + 1) → Fin (l + 1)} {m : Fin k → ℤ}
    {f f' : Input k → Forms E (Matrix n n ℝ) p}
    {g : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    {u : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    (h : FramedAt obj grade path m f x)
    (hs : ∀ j, SmoothSliceAt (f j) x)
    (hflat : FlatAt f x)
    (hg : ∀ j, SmoothSliceAt (g j) x) (hz : ∀ j, ZeroFormAt (g j) x)
    (hb : ∀ j t, t ∈ ordered p → ∀ r c, g j 0 (x, t) ![] r c ≠ 0 →
      obj r = path j ∧ obj c = path' j ∧ grade r - grade c = 0)
    (hu : ∀ j, SmoothSliceAt (u j) x) (hzu : ∀ j, ZeroFormAt (u j) x)
    (hbu : ∀ j t, t ∈ ordered p → ∀ r c, u j 0 (x, t) ![] r c ≠ 0 →
      obj r = path' j ∧ obj c = path j ∧ grade r - grade c = 0)
    (hi : ∀ j t, t ∈ ordered p → g j 0 (x, t) ![] * u j 0 (x, t) ![] = projector obj (path j))
    (hi' : ∀ j t, t ∈ ordered p → u j 0 (x, t) ![] * g j 0 (x, t) ![] = projector obj (path' j))
    (hA : ∀ j d t, t ∈ ordered p → ∀ v, f' (.inl j) d (x, t) v =
      u j 0 (x, t) ![] * f (.inl j) d (x, t) v * g j 0 (x, t) ![] +
        u j 0 (x, t) ![] * differential (g j) d (x, t) v)
    (hφ : ∀ j d t, t ∈ ordered p → ∀ v, f' (.inr j) d (x, t) v =
      u j.succ 0 (x, t) ![] * f (.inr j) d (x, t) v * g j.castSucc 0 (x, t) ![])

include h hs hflat hg hz hb hu hzu hbu hi hi'

include hA hφ in
/-- Endpoint action on an object for a gauge-related list of inputs.
Flatness of the original list suffices. -/
theorem gauge_object_of_flat (a : Fin (k + 1)) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    (objectCochain obj path' f' x a).val q σ =
      u a 0 (x, vertex (σ 0)) ![] * (objectCochain obj path f x a).val q σ *
        g a 0 (x, vertex (σ (Fin.last q))) ![] := by
  have h' := gauge_framed h hg hz hb hzu hbu hA hφ
  have hs' := gauge_smooth hs hg hz hu hzu hA hφ
  have hflat' := gauge_flat h hs hflat hg hz hb hu hzu hbu hi hi' hA
  exact gauge_object (u := fun j t => u j 0 (x, t) ![]) h h' hs hs' hflat hflat'
    hg hz hb hi hi' hA a q σ

include hA hφ in
/-- Endpoint action on an arbitrary homogeneous Taylor word on any simplex operator.
The gauge laws on the closed simplex determine the primed value. -/
theorem gauge_taylor_of_flat (hk : 0 < k) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    (faceSeries m f' x).val q σ =
      u (Fin.last k) 0 (x, vertex (σ 0)) ![] * (faceSeries m f x).val q σ *
        g 0 0 (x, vertex (σ (Fin.last q))) ![] := by
  have h' := gauge_framed h hg hz hb hzu hbu hA hφ
  have hs' := gauge_smooth hs hg hz hu hzu hA hφ
  have hflat' := gauge_flat h hs hflat hg hz hb hu hzu hbu hi hi' hA
  exact gauge_taylor (u := fun j t => u j 0 (x, t) ![]) h h' hs hs' hflat hflat'
    hg hz hb hi hi' hA hφ hk q σ

/-- The object component on the original simplex, written as an insertion
series with its edge correction. -/
theorem transform_object_series (a : Fin (k + 1)) :
    (if p = 1 then projector obj (path' a) else 0) +
      series (Fin.elim0 : Fin 0 → ℤ) (fun _ => transform m f g u (.inl a)) x =
      u a 0 (x, vertex 0) ![] * ((if p = 1 then projector obj (path a) else 0) +
        series (Fin.elim0 : Fin 0 → ℤ) (fun _ => f (.inl a)) x) *
        g a 0 (x, vertex (Fin.last p)) ![] := by
  simpa only [objectCochain, Raw.Cochain.add_val, projectorEdge, objectFaceSeries,
    faceSeries_top, Face.top_apply] using
    gauge_object_of_flat h hs hflat hg hz hb hu hzu hbu hi hi'
      (transform_object hz hzu m f) (transform_arrow hz hzu m f) a p (Face.top p)

/-- The endpoint formula for the Taylor series on the original simplex. -/
theorem transform_series (hk : 0 < k) :
    series m (transform m f g u) x = u (Fin.last k) 0 (x, vertex 0) ![] * series m f x *
      g 0 0 (x, vertex (Fin.last p)) ![] := by
  simpa only [faceSeries_top, Face.top_apply] using
    gauge_taylor_of_flat h hs hflat hg hz hb hu hzu hbu hi hi'
      (transform_object hz hzu m f) (transform_arrow hz hzu m f) hk p (Face.top p)

end GlobalResolutions.Kernel.Bar.FrameChange
