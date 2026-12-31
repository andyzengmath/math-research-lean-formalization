module

public import GlobalResolutions.FrameChangeInputs
public import GlobalResolutions.ClosedSlotUnary

@[expose] public section

/-!
# The object equation under a change of frame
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
    (h : FramedAt obj grade path m f x) (h' : FramedAt obj grade path' m f' x)
    (hs : ∀ j, SmoothSliceAt (f j) x) (hs' : ∀ j, SmoothSliceAt (f' j) x)
    (hflat : FlatAt f x) (hflat' : FlatAt f' x)
    (hg : ∀ j, SmoothSliceAt (g j) x) (hz : ∀ j, ZeroFormAt (g j) x)
    (hb : ∀ j t, t ∈ ordered p → ∀ r c, g j 0 (x, t) ![] r c ≠ 0 →
      obj r = path j ∧ obj c = path' j ∧ grade r - grade c = 0)
    (hc : ∀ j d t, t ∈ ordered p →
      homDifferential 0 (f (.inl j)) (g j) (f' (.inl j)) d (x, t) = 0)

include h h' hs hs' hflat hflat' hg hz hb hc

/-- A compatible closed function intertwines the two cochains at each
object, with the projector terms on both sides. -/
theorem object_naturality (a : Fin (k + 1)) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    g a 0 (x, vertex (σ 0)) ![] * (objectCochain obj path' f' x a).val q σ =
      (objectCochain obj path f x a).val q σ * g a 0 (x, vertex (σ (Fin.last q))) ![] := by
  have hd := word_framed (h.object a) (h'.object a) (g := fun _ => g a)
    (fun _ => hz a) (fun _ => hb a) 0
  let v := fun _ : Input 0 => f (.inl a)
  let v' := fun _ : Input 0 => f' (.inl a)
  let w := fun _ : Fin 1 => g a
  have smooth := word_smooth (f := v) (f' := v') (g := w)
    (fun _ => hs (.inl a)) (fun _ => hs' (.inl a)) (fun _ => hg a) 0
  have flat := word_flat (f := v) (f' := v') (g := w)
    (fun _ => hflat a) (fun _ => hflat' a) 0
  have closed := word_closed (m := Fin.elim0) (f := v) (f' := v') (g := w)
    (fun _ => hc a) 0
  have zero : ZeroFormAt (word v v' w 0 (.inr 0)) x := by
    rw [word_mark]
    exact hz a
  exact (hd.closed_unary_apply smooth flat (degrees_mark _ _) zero closed q σ).symm

end GlobalResolutions.Kernel.Bar.FrameChange
