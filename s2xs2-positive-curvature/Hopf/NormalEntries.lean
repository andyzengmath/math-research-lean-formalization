import Hopf.NormalChart

/-!
# Variations of the metric entries on a graph

The fields f and w take values in the latitude coordinates. The last
argument is the pair of angles. In the two-field coefficient, f is
the second variation direction, w the first.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

/-- Smooth and symmetric on a neighborhood of the indicated point. -/
structure Regular (M : Tensor) (x : Param) : Prop where
  smooth : ∀ᶠ z in 𝓝 (hor x), ContDiffAt ℝ ∞ M z
  symmetric : ∀ᶠ z in 𝓝 (hor x), sym (M z)

/-- The induced metric is constant, with the area normalization used in the paper.
The two coordinate blocks are orthogonal and the angular accelerations vanish. -/
structure Adapted (M : Tensor) (x : Param) : Prop extends Regular M x where
  invertible : (M (hor x)).IsInvertible
  orthogonal : ∀ᶠ y in 𝓝 x, ∀ i z, M (hor y) (hor i) (ver z) = 0
  parallel : ∀ᶠ y in 𝓝 x, ∀ i j, lowered (hor i) (hor j) (fderiv ℝ M (hor y)) = 0
  flat : ∀ᶠ y in 𝓝 x, ∀ i j, restriction M i j y = restriction M i j x
  area : restriction M eU eU x * restriction M eV eV x - restriction M eU eV x ^ 2 = 9/8

/-- Only the tangent pairs of the linear perturbation must vanish. -/
structure TangentZero (P : Tensor) (x : Param) : Prop extends Regular P x where
  vanish : ∀ᶠ y in 𝓝 x, ∀ i j, restriction P i j y = 0

/-- First variation in the graph direction w. -/
def firstEntry (M : Tensor) (w : Param → Param) (i j x : Param) : ℝ :=
  let A := M (hor x)
  let C := fderiv ℝ M (hor x)
  C (ver (w x)) (hor i) (hor j) +
    A (ver (d i w x)) (hor j) + A (hor i) (ver (d j w x))

/-- Mixed variation in two graph directions. -/
def bothEntry (M : Tensor) (w f : Param → Param) (i j x : Param) : ℝ :=
  let A := M (hor x)
  let C := fderiv ℝ M (hor x)
  let R := fderiv ℝ (fderiv ℝ M) (hor x)
  R (ver (w x)) (ver (f x)) (hor i) (hor j) +
    C (ver (f x)) (ver (d i w x)) (hor j) + C (ver (f x)) (hor i) (ver (d j w x)) +
    C (ver (w x)) (ver (d i f x)) (hor j) + C (ver (w x)) (hor i) (ver (d j f x)) +
    A (ver (d i w x)) (ver (d j f x)) + A (ver (d i f x)) (ver (d j w x))

def traceCurl (m : Param → Param → Param → ℝ) : Param → ℝ :=
  angularCurl (m eU eU) (m eU eV) (m eV eV)

end Hopf.Ambient.Normal
