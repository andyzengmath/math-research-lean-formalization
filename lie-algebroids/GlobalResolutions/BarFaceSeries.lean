module

public import GlobalResolutions.BarFaceSimplex
public import GlobalResolutions.BarFullFaces
public import GlobalResolutions.BarCutSeries
public import GlobalResolutions.BarCutExponent
public import GlobalResolutions.RawOuterFaces

@[expose] public section

/-!
# The Taylor series as cochain data on the faces

All restrictions of the original inputs use the same frame. At the
top simplex the full cochain differential and every cut read only
injective faces. In particular the zero extension in Face.onFaces
makes no assertion about integrating a degenerate parametrization.
-/

open CategoryTheory
open scoped Simplicial
open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Raw (Cochain signedProduct)

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {k p q : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Input k → Forms E A p) (x : E)

/-- The ordinary Taylor value on each face. For arity zero this is the
nonempty insertion series a, before the unit correction. -/
def faceSeries : Cochain (Δ[p] : SSet.{0}) A :=
  Face.onFaces fun e => series m (fun i => e.pull (f i)) x

theorem faceSeries_apply (e : Face p q) :
    (faceSeries m f x).val q e.simplex = series m (fun i => e.pull (f i)) x :=
  Face.onFaces_val _ e

@[simp] theorem faceSeries_top :
    (faceSeries m f x).val p (Face.top p) = series m f x := by
  rw [Face.top, faceSeries_apply]
  simp

theorem fullFaces_eq :
    fullFaces m f x = (Raw.full (faceSeries m f x)).val p (Face.top p) := by
  cases p with
  | zero => rfl
  | succ p =>
    simp only [fullFaces, faces, Raw.full, Face.omit_top, faceSeries_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rfl

/-- Prefix of the morphism word at the cut with a morphisms on its right. -/
def frontSeries (a : Fin (k + 1)) : Cochain (Δ[p] : SSet.{0}) A :=
  faceSeries (frontDegrees m a) (fun i => f (frontInput a i)) x

/-- Suffix at the same cut. -/
def backSeries (a : Fin (k + 1)) : Cochain (Δ[p] : SSet.{0}) A :=
  faceSeries (backDegrees m a) (fun i => f (backInput a i)) x

theorem frontSeries_slice (r s : ℕ) (g : Input k → Forms E A (r + s))
    (a : Fin (k + 1)) :
    (frontSeries m g x a).val r (Prism.slice 0 r (by omega) (Face.top (r + s))) =
      series (frontDegrees m a) (cutFront r s g a) x := by
  rw [Face.front_top, frontSeries, faceSeries_apply]
  rfl

theorem backSeries_slice (r s : ℕ) (g : Input k → Forms E A (r + s))
    (a : Fin (k + 1)) :
    (backSeries m g x a).val s (Prism.slice r s le_rfl (Face.top (r + s))) =
      series (backDegrees m a) (cutBack r s g a) x := by
  rw [Face.back_top, backSeries, faceSeries_apply]
  rfl

/-- The contribution of a fixed pair of simplex degrees and morphism cut,
with the Alexander–Whitney sign included. -/
def splitProduct (a : Fin (k + 1)) (r s : ℕ) (h : r + s = p) : A :=
  Prism.cochainProduct (outputDegree (frontDegrees m a) - r) AddMonoidHom.mul
    ((frontSeries m f x a).val r) ((backSeries m f x a).val s) h (Face.top p)

theorem splitProduct_eq (r s : ℕ) (g : Input k → Forms E A (r + s))
    (a : Fin (k + 1)) :
    splitProduct m g x a r s rfl =
      (-1 : ℝ) ^ ((outputDegree (frontDegrees m a) - r) * s) •
        (series (frontDegrees m a) (cutFront r s g a) x *
          series (backDegrees m a) (cutBack r s g a) x) := by
  rw [splitProduct, Prism.cochainProduct, AddMonoidHom.mul_apply, frontSeries_slice,
    backSeries_slice, koszul_smul_real]

end GlobalResolutions.Kernel.Bar
