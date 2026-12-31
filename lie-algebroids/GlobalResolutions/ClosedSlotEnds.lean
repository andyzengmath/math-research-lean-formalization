module

public import GlobalResolutions.BarFramedSlice
public import GlobalResolutions.ClosedSlotHom
public import GlobalResolutions.ClosedSlotOuter
public import GlobalResolutions.ClosedSlotCuts
public import GlobalResolutions.ClosedSlotPairs

@[expose] public section

/-!
# Multiplication at the two ends of a Taylor word
-/

open CategoryTheory
open scoped Simplicial Matrix.Norms.Operator
open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Raw (matrixCoeff)

namespace GlobalResolutions.Kernel.Bar.FramedAt

open ClosedSlot

variable {p k l : ℕ} {n E : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ}
    {x : E}
    {path : Fin (k + 3) → Fin (l + 1)} {m : Fin (k + 2) → ℤ}
    {f : Input (k + 2) → Forms E (Matrix n n ℝ) p} (h : FramedAt obj grade path m f x)
    (hs : ∀ i, SmoothSliceAt (f i) x) (hflat : FlatAt f x)

include h hs hflat

/-- The Taylor cochain and the Hom terms vanish. This leaves the sum over
proper cuts equal to the sum over adjacent compositions. -/
theorem cuts_eq_compositions (i : Fin (k + 2)) (hz : ZeroFormAt (f (.inr i)) x)
    (hc : HomClosedAt m f i x) :
    letI := matrixCoeff ℝ grade
    properCuts m f x = compositionCochain m f x := by
  let _ := matrixCoeff ℝ grade
  have he := h.taylor_equation_slice hs hflat
  dsimp only at he
  rw [homCochain_zeroForm i hz hc, faceSeries_zeroForm_higher m i hz (by omega)] at he
  simpa only [properCuts, map_zero, mul_zero, zero_mul, smul_zero, sub_zero, zero_add] using he

/-- A closed mark on the source side multiplies the Taylor value on the right. -/
theorem closed_source (hz : ZeroFormAt (f (.inr 0)) x) (hc : HomClosedAt m f 0 x) :
    letI := matrixCoeff ℝ grade
    pairSeries m f x 0 =
      faceSeries (m ∘ Fin.succ) (fun i => f (Sum.map Fin.succ Fin.succ i)) x *
        atVertices (f (.inr 0)) x := by
  let _ := matrixCoeff ℝ grade
  have he := h.cuts_eq_compositions hs hflat 0 hz hc
  rw [properCuts_source m hz, composition_source m f x hz, front_at_source,
    back_at_source m hz] at he
  exact he.symm

/-- A closed degree-zero mark on the target side multiplies the Taylor value
on the left. The cut and the composition have the same sign. -/
theorem closed_target (hm : m (Fin.last (k + 1)) = 0)
    (hz : ZeroFormAt (f (.inr (Fin.last (k + 1)))) x)
    (hc : HomClosedAt m f (Fin.last (k + 1)) x) :
    letI := matrixCoeff ℝ grade
    pairSeries m f x (Fin.last k) =
      atVertices (f (.inr (Fin.last (k + 1)))) x *
        faceSeries (m ∘ Fin.castSucc) (fun i => f (Sum.map Fin.castSucc Fin.castSucc i)) x := by
  let _ := matrixCoeff ℝ grade
  have he := h.cuts_eq_compositions hs hflat _ hz hc
  rw [properCuts_target m hz hm, composition_target m f x hz, front_at_target m hz,
    back_at_target] at he
  simpa only [smul_smul, koszul_sq, one_smul] using
    congrArg (koszul (k : ℤ) • ·) he.symm

end GlobalResolutions.Kernel.Bar.FramedAt
