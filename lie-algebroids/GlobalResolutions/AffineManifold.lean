module

public import GlobalResolutions.AffineFlatMatrix
public import GlobalResolutions.AffineParameter

@[expose] public section

/-!
# Rank-uniform flat correction with manifold parameters

The potential is defined by one formula on the entire parameter manifold.
Parameter charts enter only to prove smoothness through the simplex faces.
-/

open Set
open scoped ContDiff Manifold
open GlobalResolutions.Kernel GlobalResolutions.Kernel.Bar

noncomputable section

namespace GlobalResolutions.Affine

variable {M V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The same two integrals for each parameter. -/
def familyPotential (o : V) (a b : M × V → V →L[ℝ] ℝ) (g₀ : M → PosAff)
    (p : M × V) : PosAff :=
  potential o (a.curry p.1) (b.curry p.1) (g₀ p.1) p.2

/-- Reparameterization, in particular restriction to any chart, commutes
with the formula for the solution before imposing the equations. -/
theorem familyPotential_pullback {N : Type*} (φ : N → M) (o : V)
    (a b : M × V → V →L[ℝ] ℝ) (g₀ : M → PosAff) :
    familyPotential o (fun p : N × V => a (φ p.1, p.2))
      (fun p => b (φ p.1, p.2)) (g₀ ∘ φ) =
    fun p => familyPotential o a b g₀ (φ p.1, p.2) := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [FiniteDimensional ℝ V] {S : Set V} {o : V} {a b u : M × V → V →L[ℝ] ℝ}
    {x y : M × V → ℝ} {g₀ : M → PosAff}

theorem corrected_smooth (hx : SmoothFamily E S x) (hy : SmoothFamily E S y)
    (ha : SmoothFamily E S a) (hb : SmoothFamily E S b) (hu : SmoothFamily E S u) :
    SmoothFamily E S (a + y • u) ∧ SmoothFamily E S (b - x • u) := by
  have h (c : M) := corrected_extends
    (smoothFamily_iff_charts.mp hx c) (smoothFamily_iff_charts.mp hy c)
    (smoothFamily_iff_charts.mp ha c) (smoothFamily_iff_charts.mp hb c)
    (smoothFamily_iff_charts.mp hu c)
  exact ⟨smoothFamily_of_charts fun c => (h c).1, smoothFamily_of_charts fun c => (h c).2⟩

theorem familyPotential_smooth (cv : Convex ℝ S) (ho : o ∈ S)
    (ha : SmoothFamily E S a) (hb : SmoothFamily E S b)
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun t => (g₀ t).a))
    (hj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun t => (g₀ t).b)) :
    SmoothFamily E S (fun p => (familyPotential o a b g₀ p).a) ∧
      SmoothFamily E S (fun p => (familyPotential o a b g₀ p).b) := by
  have h (c : M) := potential_extends (g₀ := g₀ ∘ (chartAt E c).symm) cv ho
    (smoothFamily_iff_charts.mp ha c) (smoothFamily_iff_charts.mp hb c)
    (extends_chart_of_contMDiff hi c) (extends_chart_of_contMDiff hj c)
  exact ⟨smoothFamily_of_charts fun c => (h c).1, smoothFamily_of_charts fun c => (h c).2⟩

/-- On a smooth parameter manifold a flat pair has one jointly smooth
potential. The right logarithmic derivative determines every slice
uniquely from the prescribed value at the chosen point. -/
theorem manifold_flat_potential (cv : Convex ℝ S) (un : UniqueDiffOn ℝ S) (ho : o ∈ S)
    (ha : SmoothFamily E S a) (hb : SmoothFamily E S b)
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun t => (g₀ t).a))
    (hj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun t => (g₀ t).b))
    (h : ∀ t, Flat S (a.curry t) (b.curry t)) :
    let g := familyPotential o a b g₀
    SmoothFamily E S (fun p => (g p).a) ∧ SmoothFamily E S (fun p => (g p).b) ∧
      ∀ t, HasLogDerivative S (a.curry t) (b.curry t) (g.curry t) ∧ g (t, o) = g₀ t ∧
        ∀ f, HasLogDerivative S (a.curry t) (b.curry t) f → f o = g₀ t → EqOn f (g.curry t) S := by
  obtain ⟨hr, hs⟩ := familyPotential_smooth (g₀ := g₀) cv ho ha hb hi hj
  refine ⟨hr, hs, fun t => ?_⟩
  obtain ⟨hg, h0, huniq⟩ := flat_potential cv un (ha.slice t) (hb.slice t) (h t) ho (g₀ t)
  exact ⟨isPotential_iff_log_derivative.mp hg, h0,
    fun f hf => huniq f (isPotential_iff_log_derivative.mpr hf)⟩

/-- The correction in all simplex dimensions with a smooth parameter
manifold. The given primitive, both curvature equations, the matrix
solution and the orbit refer to exactly the same slices. -/
theorem manifold_flat_correction {n : ℕ} {o : Times n} (ho : o ∈ ordered n)
    {x y : M × Times n → ℝ} {a b u : M × Times n → Times n →L[ℝ] ℝ}
    (hx : SmoothFamily E (ordered n) x) (hy : SmoothFamily E (ordered n) y)
    (ha : SmoothFamily E (ordered n) a) (hb : SmoothFamily E (ordered n) b)
    (hu : SmoothFamily E (ordered n) u)
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun t => (g₀ t).a))
    (hj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun t => (g₀ t).b))
    (base : ∀ t, BaseEquation (ordered n) (x.curry t) (y.curry t) (a.curry t) (b.curry t))
    (β : M → Times n → Times n → Times n → ℝ)
    (h₁ : ∀ t, ∀ z ∈ ordered n, ∀ v w,
      curl (ordered n) (a.curry t) z v w = -y (t, z) * β t z v w)
    (h₂ : ∀ t, ∀ z ∈ ordered n, ∀ v w,
      curl (ordered n) (b.curry t) z v w =
        wedge (a.curry t) (b.curry t) z v w + x (t, z) * β t z v w)
    (du : ∀ t, ∀ z ∈ ordered n, ∀ v w, curl (ordered n) (u.curry t) z v w = β t z v w) :
    let ξ := a + y • u
    let ζ := b - x • u
    let g := familyPotential o ξ ζ g₀
    SmoothFamily E (ordered n) ξ ∧ SmoothFamily E (ordered n) ζ ∧
      SmoothFamily E (ordered n) (fun p => (g p).a) ∧
      SmoothFamily E (ordered n) (fun p => (g p).b) ∧
      ∀ t, (∀ z v, formMatrix (ξ.curry t) (ζ.curry t) z v =
        formMatrix (a.curry t) (b.curry t) z v - u (t, z) v • Z (x (t, z), y (t, z))) ∧
      BaseEquation (ordered n) (x.curry t) (y.curry t) (ξ.curry t) (ζ.curry t) ∧
      (∀ z ∈ ordered n, ∀ v w, curvature (ordered n) (ξ.curry t) (ζ.curry t) z v w = 0) ∧
      HasLogDerivative (ordered n) (ξ.curry t) (ζ.curry t) (g.curry t) ∧ g (t, o) = g₀ t ∧
      (∀ f, HasLogDerivative (ordered n) (ξ.curry t) (ζ.curry t) f → f o = g₀ t →
        EqOn f (g.curry t) (ordered n)) ∧
      ∀ z ∈ ordered n, (x (t, z), y (t, z)) = g (t, z) • ((g₀ t)⁻¹ • (x (t, o), y (t, o))) := by
  obtain ⟨hξ, hζ⟩ := corrected_smooth hx hy ha hb hu
  obtain ⟨hr, hs⟩ := familyPotential_smooth (g₀ := g₀) (convex_ordered n) ho hξ hζ hi hj
  refine ⟨hξ, hζ, hr, hs, fun t => ⟨?_, ?_⟩⟩
  · exact formMatrix_correction (a.curry t) (b.curry t) (u.curry t) (x.curry t) (y.curry t)
  · exact rank_uniform_flat_correction (convex_ordered n) (uniqueDiffOn_ordered n) ho
      (hx.slice t) (hy.slice t) (ha.slice t) (hb.slice t) (hu.slice t) (base t)
      (β t) (h₁ t) (h₂ t) (du t) (g₀ t)

end GlobalResolutions.Affine