module

public import Submersion.Interval.Fractions.AffineError

/-!
# Exact quadratic division on the entire closed interval

The residual has one more weighted power than the reciprocal derivative
loss. Absorbing it gives a bounded quotient and two constant coefficients.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local

variable {a z c β ρ σ A B K : ℝ} {m n : ℕ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u v : V} {f : ℝ → V}

def affineCost (a : ℝ) (m : ℕ) (K : ℝ) := K + 2^m * stretch a * K

theorem affine_jets (ha : 0 < a) (hz : |z| ≤ a+1) (m : ℕ)
    (bu : ‖u‖ ≤ K) (bv : ‖v‖ ≤ K) :
    Bound (window a) m (fun t ↦ u + (t-z) • v) (affineCost a m K) :=
  (constant_bound m bu).add ((shift_uniform ha hz m).smul (constant_bound m bv))

def errorCost (a : ℝ) (m : ℕ) (K : ℝ) := 2^m * recipCost m * affineCost a m K

theorem affine_error (ha : 0 < a) (hz : |z| ≤ a+1) (p : 0 < β) (k : 0 ≤ K)
    (s : 0 < σ) (le : σ ≤ 1) (floor : ∀ t ∈ window a, σ ≤ max β ‖t-z‖)
    (small : Rational.Small σ (m+3) K u v) :
    Bound (window a) m (fun t ↦ reciprocal z β t • (u + (t-z) • v)) (errorCost a m K) := by
  obtain ⟨l, r⟩ := small.both s le k
  have e := affine_jets ha hz m l r
  rw [show affineCost a m (K * σ^(m+2)) = affineCost a m K * σ^(m+2) by
    unfold affineCost; ring] at e
  exact absorb_pair p s le floor e

structure PairExpansion (a z β : ℝ) (m : ℕ) (B : ℝ) (f : ℝ → V) (u v : V) : Prop where
  total : Bound (window a) m f B
  const : ‖u‖ ≤ B
  lin : ‖v‖ ≤ B
  remainder : ∃ g, Bound (window a) m g B ∧
    ∀ t ∈ window a, f t = quad z β t • g t + (u + (t-z) • v)

theorem PairExpansion.lower (e : PairExpansion a z β m B f u v) (l : n ≤ m) :
    PairExpansion a z β n B f u v := by
  obtain ⟨g, b, eq⟩ := e.remainder
  exact ⟨e.total.lower l, e.const, e.lin, g, b.lower l, eq⟩

theorem pair_expansion (ha : 0 < a) (m : ℕ) (pb : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z c β ρ, Radius a z c β ρ →
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (f : ℝ → V),
      Bound (window a) (m+(m+3)) f B → ∃ u v, PairExpansion a z β m K f u v := by
  obtain ⟨J, p, approx⟩ := approximation ha m (m+2) pb
  let A := max B (max J (J + 2^m * errorCost a m J * B))
  have b : B ≤ A := le_max_left _ _
  have j : J ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨A, pb.trans b, ?_⟩
  intro z c β ρ h V _ _ _ f bf
  obtain ⟨G, R, u, v, α, γ, bg, br, bu, bv, s, eq⟩ := approx z c β ρ h V f bf
  have err := affine_error ha h.center.center h.pos p h.positive h.high h.low s
  refine ⟨u, v, (bf.lower (by omega)).weaken b, bu.trans j, bv.trans j, _,
    (bg.add (err.smul br)).weaken ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro t ht
  rw [eq t ht, smul_add, ← mul_smul, reciprocal, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (quad_pos z h.pos t).ne', one_mul]
  abel

end Submersion.Interval.Fractions
