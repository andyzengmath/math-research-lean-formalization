module

public import GlobalResolutions.FrameChangeClosed
public import GlobalResolutions.FrameChangeObject
public import GlobalResolutions.FrameChangeSlide

@[expose] public section

/-!
# Simultaneous changes of graded frame on a simplex

The matrices g send primed coordinates to original coordinates.
Their inverses u act between the corresponding summands. All
identities are imposed on the closed simplex at one parameter.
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
    {u : Fin (k + 1) → Times p → Matrix n n ℝ}
    (h : FramedAt obj grade path m f x) (h' : FramedAt obj grade path' m f' x)
    (hs : ∀ j, SmoothSliceAt (f j) x) (hs' : ∀ j, SmoothSliceAt (f' j) x)
    (hflat : FlatAt f x) (hflat' : FlatAt f' x)
    (hg : ∀ j, SmoothSliceAt (g j) x) (hz : ∀ j, ZeroFormAt (g j) x)
    (hb : ∀ j t, t ∈ ordered p → ∀ r c, g j 0 (x, t) ![] r c ≠ 0 →
      obj r = path j ∧ obj c = path' j ∧ grade r - grade c = 0)
    (hi : ∀ j t, t ∈ ordered p → g j 0 (x, t) ![] * u j t = projector obj (path j))
    (hi' : ∀ j t, t ∈ ordered p → u j t * g j 0 (x, t) ![] = projector obj (path' j))
    (hA : ∀ j d t, t ∈ ordered p → ∀ v, f' (.inl j) d (x, t) v =
      u j t * f (.inl j) d (x, t) v * g j 0 (x, t) ![] + u j t * differential (g j) d (x, t) v)
    (hφ : ∀ j d t, t ∈ ordered p → ∀ v, f' (.inr j) d (x, t) v =
      u j.succ t * f (.inr j) d (x, t) v * g j.castSucc 0 (x, t) ![])

/-- Cancel on the target summand of the primed output. -/
private theorem cancel {a b : Fin (l + 1)} {G U V B B' : Matrix n n ℝ}
    (hm : B' ∈ matrixBlock obj a b) (hi : U * G = projector obj a)
    (he : G * B' = B * V) : B' = U * B * V := by
  rw [mul_assoc, ← he, ← mul_assoc, hi, projector_mul_of_mem_matrixBlock hm]

include h hg hz hb hi hA in
/-- The structure-form change makes each comparison a closed Hom element. -/
theorem gauge_hom (j : Fin (k + 1)) :
    ∀ d t, t ∈ ordered p →
      homDifferential 0 (f (.inl j)) (g j) (f' (.inl j)) d (x, t) = 0 := by
  refine gauge_closed (b := path' j) (hg j) (hz j) ?_ ?_ (hi j) (hA j)
  · intro t ht r c hrc
    exact ⟨(hb j t ht r c hrc).1, (hb j t ht r c hrc).2.1⟩
  · intro d t ht v r c hrc
    obtain ⟨hr, hc, _⟩ := h (.inl j) d t ht v r c hrc
    exact ⟨hr, hc⟩

include h hi hφ in
/-- The morphism change gives the commutative square in every ordinary degree. -/
theorem gauge_square (j : Fin k) (d : Fin (p + 1)) (t : Times p) (ht : t ∈ ordered p)
    (v : Fin d.val → Times p) :
    g j.succ 0 (x, t) ![] * f' (.inr j) d (x, t) v =
      f (.inr j) d (x, t) v * g j.castSucc 0 (x, t) ![] := by
  have hm : f (.inr j) d (x, t) v ∈ matrixBlock obj (path j.succ) (path j.castSucc) := by
    intro r c hrc
    obtain ⟨hr, hc, _⟩ := h (.inr j) d t ht v r c hrc
    exact ⟨hr, hc⟩
  rw [hφ j d t ht v, ← mul_assoc, ← mul_assoc, hi _ t ht, projector_mul_of_mem_matrixBlock hm]

include h h' hs hs' hflat hflat' hg hz hb hi hi' hA

/-- The object series, including its edge projector, changes by the two
endpoint matrices. This includes a word with no morphisms. -/
theorem gauge_object (a : Fin (k + 1)) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    (objectCochain obj path' f' x a).val q σ =
      u a (vertex (σ 0)) * (objectCochain obj path f x a).val q σ *
        g a 0 (x, vertex (σ (Fin.last q))) ![] :=
  cancel (h'.objectCochain_block a q σ) (hi' a _ (vertex_mem_ordered _))
    (object_naturality h h' hs hs' hflat hflat' hg hz hb (gauge_hom h hg hz hb hi hA) a q σ)

include hφ in
/-- In positive arity all intermediate changes of frame cancel.
The inverse at the target acts at the first vertex, and the change at
the source acts at the last. -/
theorem gauge_taylor (hk : 0 < k) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    (faceSeries m f' x).val q σ =
      u (Fin.last k) (vertex (σ 0)) * (faceSeries m f x).val q σ *
        g 0 0 (x, vertex (σ (Fin.last q))) ![] := by
  cases k with
  | zero => exact (Nat.lt_irrefl _ hk).elim
  | succ k =>
    exact cancel (h'.faceSeries_block q σ) (hi' _ _ (vertex_mem_ordered _))
      (taylor_naturality h h' hs hs' hflat hflat' hg hz hb
        (gauge_hom h hg hz hb hi hA) (gauge_square h hi hφ) q σ)

/-- The object component on the original simplex, written as an insertion
series with its edge correction. -/
theorem gauge_object_series (a : Fin (k + 1)) :
    (if p = 1 then projector obj (path' a) else 0) +
      series (Fin.elim0 : Fin 0 → ℤ) (fun _ => f' (.inl a)) x =
      u a (vertex 0) * ((if p = 1 then projector obj (path a) else 0) +
        series (Fin.elim0 : Fin 0 → ℤ) (fun _ => f (.inl a)) x) *
        g a 0 (x, vertex (Fin.last p)) ![] := by
  simpa only [objectCochain, Raw.Cochain.add_val, projectorEdge, objectFaceSeries,
    faceSeries_top, Face.top_apply] using
    gauge_object h h' hs hs' hflat hflat' hg hz hb hi hi' hA a p (Face.top p)

include hφ in
/-- The endpoint formula for the Taylor series on the original simplex. -/
theorem gauge_series (hk : 0 < k) :
    series m f' x = u (Fin.last k) (vertex 0) * series m f x *
      g 0 0 (x, vertex (Fin.last p)) ![] := by
  simpa only [faceSeries_top, Face.top_apply] using
    gauge_taylor h h' hs hs' hflat hflat' hg hz hb hi hi' hA hφ hk p (Face.top p)

end GlobalResolutions.Kernel.Bar.FrameChange
