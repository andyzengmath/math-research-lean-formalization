module

public import GlobalResolutions.FrameChangeInputs
public import GlobalResolutions.FrameChangePair
public import GlobalResolutions.ClosedSlotSlide

@[expose] public section

/-!
# Passing through the full string of squares
-/

open CategoryTheory
open scoped Simplicial Matrix.Norms.Operator
open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar.FrameChange

open ClosedSlot

/-- Move through adjacent squares, alternating the equality across
a square with the equality of the two mergers at its upper vertex. -/
private theorem through_word {k : ℕ} {A : Type*} (P : Fin (k + 2) → Fin (k + 1) → A)
    (square : ∀ a, P a.castSucc a = P a.succ a)
    (slide : ∀ i : Fin k, P i.succ.castSucc i.succ = P i.succ.castSucc i.castSucc) :
    P (Fin.last (k + 1)) (Fin.last k) = P 0 0 := by
  have move (a : Fin (k + 1)) : P a.castSucc a = P 0 0 := by
    induction a using Fin.induction with
    | zero => rfl
    | succ i ih => exact (slide i).trans ((square i.castSucc).symm.trans ih)
  exact (square (Fin.last k)).symm.trans (move _)

variable {p k l : ℕ} {n E : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {x : E}
    {path path' : Fin (k + 2) → Fin (l + 1)} {m : Fin (k + 1) → ℤ}
    {f f' : Input (k + 1) → Forms E (Matrix n n ℝ) p}
    {g : Fin (k + 2) → Forms E (Matrix n n ℝ) p}
    (h : FramedAt obj grade path m f x) (h' : FramedAt obj grade path' m f' x)
    (hs : ∀ j, SmoothSliceAt (f j) x) (hs' : ∀ j, SmoothSliceAt (f' j) x)
    (hflat : FlatAt f x) (hflat' : FlatAt f' x)
    (hg : ∀ j, SmoothSliceAt (g j) x) (hz : ∀ j, ZeroFormAt (g j) x)
    (hb : ∀ j t, t ∈ ordered p → ∀ r c, g j 0 (x, t) ![] r c ≠ 0 →
      obj r = path j ∧ obj c = path' j ∧ grade r - grade c = 0)
    (hc : ∀ j d t, t ∈ ordered p →
      homDifferential 0 (f (.inl j)) (g j) (f' (.inl j)) d (x, t) = 0)

include h h' hs hs' hflat hflat' hg hz hb hc

/-- A compatible family of closed functions acts on a Taylor value only
at the two endpoints. The functions need not be invertible. -/
theorem taylor_naturality
    (hsq : ∀ (j : Fin (k + 1)) d t, t ∈ ordered p → ∀ v,
      g j.succ 0 (x, t) ![] * f' (.inr j) d (x, t) v =
        f (.inr j) d (x, t) v * g j.castSucc 0 (x, t) ![])
    (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    g (Fin.last (k + 1)) 0 (x, vertex (σ 0)) ![] * (faceSeries m f' x).val q σ =
      (faceSeries m f x).val q σ * g 0 0 (x, vertex (σ (Fin.last q))) ![] := by
  have framed := word_framed h h' hz hb
  have smooth := word_smooth hs hs' hg
  have flat := word_flat (g := g) hflat hflat'
  have closed := word_closed (m := m) hc
  have zero (i : Fin (k + 2)) : ZeroFormAt (word f f' g i (.inr i)) x := by
    rw [word_mark]
    exact hz i
  have source := (framed 0).closed_source_apply (smooth 0) (flat 0) (zero 0) (closed 0) q σ
  have target := (framed (Fin.last _)).closed_target_apply (smooth _) (flat _)
    (degrees_mark _ _) (zero _) (closed _) q σ
  rw [degrees_source, word_source, word_mark] at source
  rw [degrees_target, word_target, word_mark] at target
  rw [← source, ← target]
  let P := fun i => pairSeries (degrees m i) (word f f' g i) x
  have slide (i : Fin k) : P i.succ.castSucc i.succ = P i.succ.castSucc i.castSucc := by
    cases k with
    | zero => exact Fin.elim0 i
    | succ k =>
      exact (framed i.succ.castSucc).closed_interior (smooth _) (flat _) i (zero _) (closed _)
  exact congrArg (fun c => c.val q σ) (through_word P (pair_step hz hsq) slide)

end GlobalResolutions.Kernel.Bar.FrameChange
