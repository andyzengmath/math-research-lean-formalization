module

public import Submersion.Factorization.Compression.Circle
public import Submersion.Factorization.Compression.Rows

/-!
# A single unit circle curve compares every scalar multiple
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Compression

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {q : ℝ → H} {I : Set ℝ}

theorem reduce (d : UnitCurve I q) :
    ∃ u : ℝ → Space 2, UnitCurve I u ∧
      ∀ w : ℝ → ℝ, ContDiffOn ℝ 2 w I → ∀ x ∈ I, Compares (w • q) (w • u) x := by
  obtain ⟨h,r⟩ := signed_norm d.op d.velocity
  obtain ⟨φ,b⟩ := phase_exists d.op r.regular
  have e : Motion I q h := ⟨d, r.regular, fun x hx ↦ by rw [← r.size x hx, sq_abs]⟩
  refine ⟨circle φ, b.motion.toUnitCurve, fun w s x hx ↦ compare_row e b.motion hx s ?_⟩
  rw [b.acceleration hx]
  exact e.minimum hx (r.bound x hx)

theorem Compares.congr {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {q q' : ℝ → H} {u u' : ℝ → K} {x : ℝ} (d : Compares q u x)
    (a : q' =ᶠ[𝓝 x] q) (b : u' =ᶠ[𝓝 x] u) : Compares q' u' x := by
  constructor
  · rw [a.eq_of_nhds, b.eq_of_nhds, d.value]
  · rw [a.deriv_eq, b.deriv_eq, d.first]
  rw [a.deriv.deriv_eq, b.deriv.deriv_eq]
  exact d.second

end Submersion.Factorization.Compression
