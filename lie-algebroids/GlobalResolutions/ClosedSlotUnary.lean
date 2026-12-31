module

public import GlobalResolutions.BarFramedSlice
public import GlobalResolutions.ClosedSlotHom
public import GlobalResolutions.ClosedSlotVertex
public import GlobalResolutions.ClosedSlotCuts

@[expose] public section

/-!
# Intertwining the two object cochains
-/

open CategoryTheory
open scoped Simplicial Matrix.Norms.Operator
open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Raw (matrixCoeff)

namespace GlobalResolutions.Kernel.Bar.FramedAt

open ClosedSlot

variable {p l : ℕ} {n E : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ}
    {x : E}
    {path : Fin 2 → Fin (l + 1)} {m : Fin 1 → ℤ}
    {f : Input 1 → Forms E (Matrix n n ℝ) p} (h : FramedAt obj grade path m f x)
    (hs : ∀ i, SmoothSliceAt (f i) x) (hflat : FlatAt f x)
    (hm : m 0 = 0) (hz : ZeroFormAt (f (.inr 0)) x) (hc : HomClosedAt m f 0 x)

include h hs hflat hm hz hc

/-- A closed degree-zero function intertwines the object cochains. Each object
cochain includes its summand projection on every edge. -/
theorem closed_unary :
    letI := matrixCoeff ℝ grade
    let r := objectCochain obj path f x
    let v := atVertices (f (.inr 0)) x
    r 1 * v = v * r 0 := by
  let _ := matrixCoeff ℝ grade
  have he := h.taylor_equation_slice hs hflat
  have hd : outputDegree m = 0 := by simp [outputDegree, hm]
  dsimp only at he
  rw [← properCuts, properCuts_one, homCochain_zeroForm 0 hz hc,
    faceSeries_unary m hz, differential_atVertices, hd, koszul_zero, one_smul] at he
  have hv : compositionCochain m f x = 0 := by simp [compositionCochain]
  simp only [hv, zero_add, add_zero] at he
  exact sub_eq_zero.mp he

/-- On every simplex the target acts on the last vertex value and the first
vertex value acts on the source. -/
theorem closed_unary_apply (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    let r := objectCochain obj path f x
    let g := f (.inr 0)
    (r 1).val q σ * g 0 (x, vertex (σ (Fin.last q))) ![] =
      g 0 (x, vertex (σ 0)) ![] * (r 0).val q σ := by
  let _ := matrixCoeff ℝ grade
  have he := congrArg (fun v : Raw.Cochain (Δ[p] : SSet.{0}) (Matrix n n ℝ) =>
    v.val q σ) (h.closed_unary hs hflat hm hz hc)
  rw [mul_atVertices, atVertices_mul _ _ (atVertices_grade h 0 hm)] at he
  exact he

end GlobalResolutions.Kernel.Bar.FramedAt
