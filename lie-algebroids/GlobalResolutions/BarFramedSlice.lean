module

public import GlobalResolutions.InsertedFramed
public import GlobalResolutions.BarSmoothSlice
public import GlobalResolutions.BarCochainParameters
public import GlobalResolutions.BarSimplexCharts
public import GlobalResolutions.BarChartEdge

@[expose] public section

/-!
# Framed cochain equations for smooth data at one parameter

Freeze the parameter on the real line and apply the proved identities
to that constant family. The parameter type itself is arbitrary.
-/

open CategoryTheory
open scoped Simplicial Matrix.Norms.Operator
open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Raw (matrixCoeff)
open Set

namespace GlobalResolutions.Kernel.Bar.FramedAt

variable {p k l : ℕ} {n E : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {x : E}

section Objects

variable {path : Fin (k + 1) → Fin (l + 1)} {m : Fin k → ℤ}
    {f : Input k → Forms E (Matrix n n ℝ) p} (h : FramedAt obj grade path m f x)
    (hs : ∀ i, SmoothSliceAt (f i) x) (hflat : FlatAt f x)

include h hs hflat

/-- The object equation over a single parameter, including the edge unit. -/
theorem object_mc_slice (a : Fin (k + 1)) :
    letI := matrixCoeff ℝ grade
    let r := objectCochain obj path f x a
    Raw.differential r + r * r = 0 := by
  let _ := matrixCoeff ℝ grade
  let g := fun _ : ℝ => x
  have hh : FramedAt obj grade path m (family f g) 0 := h
  have he := hh.object_mc_of_flat (fun i => (hs i).freeze) uniqueDiffOn_univ (mem_univ 0)
    ((flatAt_family_iff f g 0).mpr hflat) a
  dsimp only at he
  rw [objectCochain_family] at he
  exact he

end Objects

variable {path : Fin (k + 2) → Fin (l + 1)} {m : Fin (k + 1) → ℤ}
    {f : Input (k + 1) → Forms E (Matrix n n ℝ) p} (h : FramedAt obj grade path m f x)
    (hs : ∀ i, SmoothSliceAt (f i) x) (hflat : FlatAt f x)

include h hs hflat

/-- Every positive arity, including morphisms with nonzero Hom differential. -/
theorem taylor_equation_slice :
    letI := matrixCoeff ℝ grade
    let r := objectCochain obj path f x
    let v := faceSeries m f x
    Raw.differential v + r (Fin.last _) * v - koszul (outputDegree m) • (v * r 0) +
        (∑ i : Fin k, koszul (cutExponent m i.succ.castSucc) •
          (frontSeries m f x i.succ.castSucc * backSeries m f x i.succ.castSucc)) =
      homCochain m f x + compositionCochain m f x := by
  let _ := matrixCoeff ℝ grade
  let g := fun _ : ℝ => x
  have hh : FramedAt obj grade path m (family f g) 0 := h
  have he := hh.taylor_equation_of_flat (fun i => (hs i).freeze) uniqueDiffOn_univ (mem_univ 0)
    ((flatAt_family_iff f g 0).mpr hflat)
  simp only [objectCochain_family, faceSeries_family, frontSeries_family, backSeries_family,
    homCochain_family, compositionCochain_family] at he
  exact he

end GlobalResolutions.Kernel.Bar.FramedAt
