module

public import GlobalResolutions.FrameChangeGauge
public import GlobalResolutions.GaugeCurvature
public import GlobalResolutions.GaugeInputs

@[expose] public section

/-!
# Flatness under a change of graded frame

The inverse on the target summand turns the curvature comparison into
conjugation. The primed curvature is supported there by its derived
regularity and grading.
-/

open GlobalResolutions.Kernel.Twist
open scoped Matrix.Norms.Operator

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

include h hs hg hz hb hu hzu hbu hi hi' hA

/-- The full curvature transforms by conjugation on each summand.
Only the structure-form part of the transformation is needed. -/
theorem gauge_curvature (a : Fin (k + 1)) (d : Fin (p + 1))
    {t : Times p} (ht : t ∈ ordered p) (v : Fin d.val → Times p) :
    curvature (f' (.inl a)) d (x, t) v =
      u a 0 (x, t) ![] * curvature (f (.inl a)) d (x, t) v * g a 0 (x, t) ![] := by
  let V := fun _ : Input 0 => f (.inl a)
  let W := fun _ : Input 0 => f' (.inl a)
  let G := fun _ : Fin 1 => g a
  let U := fun _ : Fin 1 => u a
  have hw := gauge_framed (f' := W) (g := G) (u := U) (path' := fun _ => path' a)
    (h.object a) (fun _ => hg a) (fun _ => hz a) (fun _ => hb a)
    (fun _ => hzu a) (fun _ => hbu a) (fun _ => hA a) (fun i => Fin.elim0 i)
  have sw := gauge_smooth (f := V) (f' := W) (g := G) (u := U) (fun _ => hs (.inl a))
    (fun _ => hg a) (fun _ => hz a) (fun _ => hu a) (fun _ => hzu a)
    (fun _ => hA a) (fun i => Fin.elim0 i)
  have hc := gauge_hom (u := fun j s => u j 0 (x, s) ![]) h hg hz hb hi hA a
  have he := curvature_naturality (hs (.inl a)) (sw (.inl 0)) (hg a) (hz a) hc d ht v
  have hm := projector_mul_of_mem_matrixBlock (curvature_mem_block hw sw 0 d ht v)
  calc
    _ = projector obj (path' a) * curvature (f' (.inl a)) d (x, t) v := hm.symm
    _ = _ := by rw [← hi' a t ht, mul_assoc, he, mul_assoc]

include hflat in
/-- A flat input stays flat under a smooth change of graded frame. -/
theorem gauge_flat : FlatAt f' x := by
  intro a d t ht
  apply ContinuousAlternatingMap.ext
  intro v
  rw [gauge_curvature h hs hg hz hb hu hzu hbu hi hi' hA a d ht v, hflat a d t ht]
  simp

end GlobalResolutions.Kernel.Bar.FrameChange
