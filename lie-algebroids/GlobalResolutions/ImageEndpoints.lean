module

public import GlobalResolutions.ImageGauge

@[expose] public section

/-!
# Ambient matrices independent of the chosen frame

A value in coordinates becomes an ambient matrix by applying the
target columns on the left and the source rows on the right.
The two endpoint transitions then cancel separately.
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

include F in
/-- The ambient matrix is supported on the two moving images. -/
theorem supported (a b : Fin (k + 1)) {s t : Times p}
    (hs : s ∈ ordered p) (ht : t ∈ ordered p) (V : Matrix n n ℝ) :
    P a 0 (x, s) ![] * (C a 0 (x, s) ![] * V * D b 0 (x, t) ![]) * P b 0 (x, t) ![] =
      C a 0 (x, s) ![] * V * D b 0 (x, t) ![] := by
  rw [← mul_assoc, ← mul_assoc, F.image_columns a s hs, mul_assoc, F.rows_image b t ht]

include F F'

/-- A change at each endpoint cancels in the ambient matrix. -/
theorem cancel_endpoints (a b : Fin (k + 1)) {s t : Times p}
    (hs : s ∈ ordered p) (ht : t ∈ ordered p) {V W : Matrix n n ℝ}
    (he : W = transition D' C a 0 (x, s) ![] * V * transition D C' b 0 (x, t) ![]) :
    C' a 0 (x, s) ![] * W * D' b 0 (x, t) ![] =
      C a 0 (x, s) ![] * V * D b 0 (x, t) ![] := by
  rw [he, ← mul_assoc, ← mul_assoc, F'.columns_transition F a s hs,
    mul_assoc, F'.rows_transition F b t ht]

variable
    (h : FramedAt obj grade path m f x)
    (hs : ∀ i, SmoothSliceAt (f i) x)
    (hp : ∀ j, ZeroFormAt (P j) x)
    (ha : PreservesImage P f x)
    (hflat : FlatOnImage P f x)

include h hs hp ha hflat

/-- The object cochain gives a single ambient value, including the edge term. -/
theorem object_eq (a : Fin (k + 1)) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    C' a 0 (x, vertex (σ 0)) ![] *
        (objectCochain obj coord' (transform m f C' D') x a).val q σ *
        D' a 0 (x, vertex (σ (Fin.last q))) ![] =
      C a 0 (x, vertex (σ 0)) ![] *
        (objectCochain obj coord (transform m f C D) x a).val q σ *
        D a 0 (x, vertex (σ (Fin.last q))) ![] :=
  F.cancel_endpoints F' a a (vertex_mem_ordered _) (vertex_mem_ordered _)
    (F.object_gauge F' h hs hp ha hflat a q σ)

/-- The same equality holds for every positive-arity Taylor value. -/
theorem taylor_eq (hk : 0 < k) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    C' (Fin.last k) 0 (x, vertex (σ 0)) ![] *
        (faceSeries m (transform m f C' D') x).val q σ *
        D' 0 0 (x, vertex (σ (Fin.last q))) ![] =
      C (Fin.last k) 0 (x, vertex (σ 0)) ![] *
        (faceSeries m (transform m f C D) x).val q σ *
        D 0 0 (x, vertex (σ (Fin.last q))) ![] :=
  F.cancel_endpoints F' (Fin.last k) 0 (vertex_mem_ordered _) (vertex_mem_ordered _)
    (F.taylor_gauge F' h hs hp ha hflat hk q σ)

end GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame
