module

public import GlobalResolutions.AffineManifold
public import GlobalResolutions.AffinePrimitive

@[expose] public section

/-!
# From a full affine Maurer–Cartan simplex to a flat matrix and potential

All derivatives are relative to the ordered simplex. The fields of the
input are x, y, the two one-forms and a closed two-form. The primitive
is the radial integral of that two-form, computed for the same family.
-/

open Set
open scoped ContDiff Manifold
open GlobalResolutions.Kernel GlobalResolutions.Kernel.Bar

noncomputable section

namespace GlobalResolutions.Affine

/-- The five relative Maurer–Cartan equations with joint smoothness through
faces. The base equation contains both dx = xa + yb and dy = 0. -/
structure MCSimplex (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (n : ℕ) where
  x : M × Times n → ℝ
  y : M × Times n → ℝ
  a : M × Times n → Times n →L[ℝ] ℝ
  b : M × Times n → Times n →L[ℝ] ℝ
  β : M × Times n → Times n [⋀^Fin 2]→L[ℝ] ℝ
  smooth_x : SmoothFamily E (ordered n) x
  smooth_y : SmoothFamily E (ordered n) y
  smooth_a : SmoothFamily E (ordered n) a
  smooth_b : SmoothFamily E (ordered n) b
  smooth_β : SmoothFamily E (ordered n) β
  base : ∀ r, BaseEquation (ordered n) (x.curry r) (y.curry r) (a.curry r) (b.curry r)
  da : ∀ r, ∀ z ∈ ordered n, ∀ v w,
    curl (ordered n) (a.curry r) z v w = -y (r, z) * β (r, z) ![v, w]
  db : ∀ r, ∀ z ∈ ordered n, ∀ v w,
    curl (ordered n) (b.curry r) z v w =
      wedge (a.curry r) (b.curry r) z v w + x (r, z) * β (r, z) ![v, w]
  closed : ∀ r, ∀ z ∈ ordered n, extDerivWithin (β.curry r) (ordered n) z = 0

namespace MCSimplex

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}

variable (s : MCSimplex E M n) (o : Times n)

def primitive := relativePrimitive o s.β

def scaleForm := s.a + s.y • s.primitive o

def shiftForm := s.b - s.x • s.primitive o

def solution (g₀ : M → PosAff) := familyPotential o (s.scaleForm o) (s.shiftForm o) g₀

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] {o}

/-- A full MC simplex supplies its own primitive. The same u corrects the
matrix, has zero pullback on all root edges and supplies the smooth
solution with prescribed initial values and the corresponding base orbit. -/
theorem flat_solution (ho : o ∈ ordered n) (g₀ : M → PosAff)
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun r => (g₀ r).a))
    (hj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun r => (g₀ r).b)) :
    let u := s.primitive o
    let ξ := s.scaleForm o
    let ζ := s.shiftForm o
    let g := s.solution o g₀
    SmoothFamily E (ordered n) u ∧
    (∀ r, ∀ z ∈ ordered n, extDerivWithin (alternatingOne (u.curry r)) (ordered n) z = s.β (r, z)) ∧
    (∀ r, ∀ p ∈ ordered n, EqOn (edgePullback o p (u.curry r)) 0 (Icc 0 1)) ∧
    SmoothFamily E (ordered n) ξ ∧ SmoothFamily E (ordered n) ζ ∧
    SmoothFamily E (ordered n) (fun p => (g p).a) ∧
    SmoothFamily E (ordered n) (fun p => (g p).b) ∧
    ∀ r, (∀ z v, formMatrix (ξ.curry r) (ζ.curry r) z v =
      formMatrix (s.a.curry r) (s.b.curry r) z v - u (r, z) v • Z (s.x (r, z), s.y (r, z))) ∧
    BaseEquation (ordered n) (s.x.curry r) (s.y.curry r) (ξ.curry r) (ζ.curry r) ∧
    (∀ z ∈ ordered n, ∀ v w, curvature (ordered n) (ξ.curry r) (ζ.curry r) z v w = 0) ∧
    HasLogDerivative (ordered n) (ξ.curry r) (ζ.curry r) (g.curry r) ∧ g (r, o) = g₀ r ∧
    (∀ f, HasLogDerivative (ordered n) (ξ.curry r) (ζ.curry r) f → f o = g₀ r →
      EqOn f (g.curry r) (ordered n)) ∧
    ∀ z ∈ ordered n, (s.x (r, z), s.y (r, z)) =
      g (r, z) • ((g₀ r)⁻¹ • (s.x (r, o), s.y (r, o))) := by
  obtain ⟨hu, hd, he⟩ := simplex_two_form_primitive ho s.smooth_β s.closed
  refine ⟨hu, hd, he, ?_⟩
  apply manifold_flat_correction (g₀ := g₀) ho s.smooth_x s.smooth_y s.smooth_a s.smooth_b hu
    hi hj s.base (fun r z v w => s.β (r, z) ![v, w]) s.da s.db
  intro r z hz v w
  exact (radialTwo_derivative (convex_ordered n) (uniqueDiffOn_ordered n)
    ho (s.smooth_β.slice r) (s.closed r) hz).2 v w

end MCSimplex
end GlobalResolutions.Affine