module

public import GlobalResolutions.AffineParameter
public import GlobalResolutions.AffineTwoPoincare

@[expose] public section

/-!
# A relative primitive on a family of closed simplices

The parameter is fixed throughout the exterior derivative. In the edge
condition the direction is the actual derivative of the affine segment.
-/

open Set
open scoped ContDiff Manifold
open GlobalResolutions.Kernel GlobalResolutions.Kernel.Bar

noncomputable section

namespace GlobalResolutions.Affine

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Pull back a one-form by the oriented edge o to p on the closed interval. -/
def edgePullback (o p : V) (u : OneForm V) (t : ℝ) : ℝ [⋀^Fin 1]→L[ℝ] ℝ :=
  (alternatingOne u (o + t • (p - o))).compContinuousLinearMap
    (fderivWithin ℝ (fun s : ℝ => o + s • (p - o)) (Icc 0 1) t)

theorem radialTwo_pullback {S : Set V} {o p : V} {t : ℝ} {β : TwoForm V}
    (cv : Convex ℝ S) (ho : o ∈ S) (hp : p ∈ S) (hβ : ContinuousOn β S)
    (ht : t ∈ Icc (0 : ℝ) 1) : edgePullback o p (radialTwo o β) t = 0 := by
  have hd : HasDerivAt (fun s : ℝ => o + s • (p - o)) (p - o) t := by
    simpa using ((hasDerivAt_id' t).smul_const (p - o)).const_add o
  rw [edgePullback, hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin
    (uniqueDiffOn_Icc_zero_one _ ht)]
  apply ContinuousAlternatingMap.ext
  intro v
  change radialTwo o β (o + t • (p - o)) (v 0 • (p - o)) = 0
  rw [map_smul, radialTwo_edge cv ho hβ hp ht, smul_zero]

/-- Fix one center in the simplex for every parameter. -/
def relativePrimitive (o : V) (β : M × V → V [⋀^Fin 2]→L[ℝ] ℝ) (p : M × V) : V →L[ℝ] ℝ :=
  radialTwo o (β.curry p.1) p.2

theorem relativePrimitive_pullback {N : Type*} (f : N → M)
    (o : V) (β : M × V → V [⋀^Fin 2]→L[ℝ] ℝ) :
    relativePrimitive o (fun p : N × V => β (f p.1, p.2)) =
      fun p => relativePrimitive o β (f p.1, p.2) := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem relativePrimitive_smooth [FiniteDimensional ℝ V]
    {S : Set V} {o : V} {β : M × V → V [⋀^Fin 2]→L[ℝ] ℝ}
    (cv : Convex ℝ S) (ho : o ∈ S) (hβ : SmoothFamily E S β) :
    SmoothFamily E S (relativePrimitive o β) := by
  apply smoothFamily_of_charts
  intro c
  have hc := smoothFamily_iff_charts.mp hβ c
  have he := radialTwo_extends cv hc ho
  exact he

/-- The relative Poincaré identity and the edge condition on the same
smooth primitive, including dimensions zero and one. -/
theorem simplex_two_form_primitive {n : ℕ} {o : Times n} (ho : o ∈ ordered n)
    {β : M × Times n → Times n [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : SmoothFamily E (ordered n) β)
    (hc : ∀ r, ∀ z ∈ ordered n, extDerivWithin (β.curry r) (ordered n) z = 0) :
    let u := relativePrimitive o β
    SmoothFamily E (ordered n) u ∧
      (∀ r, ∀ z ∈ ordered n, extDerivWithin (alternatingOne (u.curry r)) (ordered n) z = β (r, z)) ∧
      ∀ r, ∀ p ∈ ordered n, EqOn (edgePullback o p (u.curry r)) 0 (Icc 0 1) := by
  refine ⟨relativePrimitive_smooth (convex_ordered n) ho hβ, ?_, ?_⟩
  · intro r z hz
    have hd := radialTwo_poincare (β := β.curry r) (convex_ordered n) (uniqueDiffOn_ordered n)
      ho (hβ.slice r) (hc r) hz
    exact hd
  · intro r p hp t ht
    have hd := radialTwo_pullback (β := β.curry r) (convex_ordered n) ho hp
      (extends_differentiable (hβ.slice r)).continuousOn ht
    exact hd

end GlobalResolutions.Affine