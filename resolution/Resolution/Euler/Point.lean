module

public import Resolution.Euler.Anchor
public import Resolution.Flatness.Main

/-!
# Euler-invariant modules at a point

If the parameter space is a point, the homogeneous matrices of an Euler-invariant module are
matrices of real polynomials. Since smooth functions are flat over real polynomials, every graded
resolution over the polynomials is a resolution over smooth germs, in every normal codimension
(Corollary 6.12 of the paper).
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E] {V : Opens E}
  {c e : ℕ}

/-- Over a point, the function defined by a polynomial matrix is given by its only fibre. -/
private theorem valueMatrix_eq_of_subsingleton {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Poly V c))
    (s : V) : valueMatrix A = fun x ↦ (A.map (fibre s)).map (MvPolynomial.eval x.2) := by
  ext1 ⟨t, y⟩
  obtain rfl : (s : E) = t := Subsingleton.elim _ _
  exact valueMatrix_of_mem A s.2

/-- Over a point, a complex that is exact over the real polynomials is exact on smooth germs at
every point. -/
theorem GradedComplex.smoothExact_of_subsingleton (K : GradedComplex V c)
    (ex : ∀ s, K.FibreExact s) (s : V) (y : Coord c) : K.SmoothExact s y := by
  intro i
  refine exact_toGerm_of_exactNear (K.d_mul_d ex i) ?_
  rw [valueMatrix_eq_of_subsingleton _ s, valueMatrix_eq_of_subsingleton _ s]
  exact exactNear_of_exact (ex s i) _

/-- **Resolutions of Euler-invariant modules at a point** (Corollary 6.12). Let the parameter space
be a point. A module of smooth vector fields that is finitely generated near the origin, tangent to
the origin and invariant under the bracket with the radial Euler field has a finite resolution near
the origin: it is the smooth image of the first matrix of a graded complex of polynomial matrices
that is exact on smooth germs at every point. -/
theorem euler_point_resolution (hc : 1 ≤ c) {F : FieldModule E c} {s₀ : E}
    (β : Module.Basis (Fin e) ℝ E) (fg : LocallyFinitelyGenerated F (s₀, 0))
    (tan : ∀ᶠ s in 𝓝 s₀, TangentAt F s)
    (inv : ∀ᶠ q in 𝓝 (s₀, (0 : Coord c)), EulerInvariantAt F q) :
    ∃ (V : Opens E) (ε : ℝ) (n : ℕ) (w : Fin n → ℕ) (A : Matrix (Fin (e + c)) (Fin n) (Poly V c))
      (K : GradedComplex V c), s₀ ∈ V ∧ 0 < ε ∧
        K.StartsWith (frameWeight e c) (fun i ↦ (w i : ℤ)) A ∧ K.length ≤ c + 1 ∧
        (∀ s y, K.SmoothExact s y) ∧
          ∀ (s : V), ∀ y ∈ Metric.ball (0 : Coord c) ε,
            F ((s : E), y) = (imageAt A s y).map (fieldOf β ((s : E), y)) := by
  obtain ⟨V, ε, n, w, A, hs, pos, hA, gen⟩ := exists_homogeneous_anchor β fg tan inv
  have hr : HReal (fun i ↦ (w i : ℤ)) A := fun D s s' ↦ by rw [Subsingleton.elim s s']
  obtain ⟨V', _, hs', K, st, len, ex, gen', -⟩ := euler_realization hc β hA hr gen ⟨s₀, hs⟩
  exact ⟨V', ε, n, w, _, K, hs', pos, st, len, K.smoothExact_of_subsingleton ex, gen'⟩

end Resolution
