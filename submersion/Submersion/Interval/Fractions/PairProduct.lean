module

public import Submersion.Interval.Fractions.PairExpansion
public import Submersion.Interval.Rational.Expansion

/-!
# Products of affine expansions on the closed interval

The two remainders multiply using the real and imaginary coefficient
rules at a conjugate root. This applies to both rectangular blocks.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local Local.Rational

variable {a z c β ρ A B K : ℝ} {m n b q r L : ℕ}
  {Z : ℝ → Mat b r} {Y : ℝ → Mat r q} {W : ℝ → Mat b q}
  {P Q : Mat b r} {U V : Mat r q}

def pairCost (a : ℝ) (m r : ℕ) (A B : ℝ) :=
  productCost m r A B + productCost m r (affineCost a m A) B + productCost m r A B

theorem PairExpansion.product (ha : 0 < a) (hz : |z| ≤ a+1)
    (e : PairExpansion a z β m A Z P Q) (f : PairExpansion a z β m B Y U V) :
    ∃ g, Bound (window a) m g (pairCost a m r A B) ∧
      ∀ t ∈ window a, mix (Z t) (Y t) = quad z β t • g t +
        (realPart β P Q U V + (t-z) • imagPart P Q U V) := by
  obtain ⟨l, bl, el⟩ := e.remainder
  obtain ⟨g, bg, eg⟩ := f.remainder
  have pair := (affine_jets ha hz m e.const e.lin).mix_bound bg
  have ll : Bound (window a) m (fun _ ↦ mix Q V) (productCost m r A B) :=
    (constant_bound m e.lin).mix_bound (constant_bound m f.lin)
  refine ⟨_, ((bl.mix_bound f.total).add pair).add ll, ?_⟩
  intro t ht
  simp only [el t ht, eg t ht, Rational.realPart, imagPart, mix_add, add_mix,
    smul_mix, mix_smul, quad]
  module

def residueCost (a : ℝ) (n r : ℕ) (A B : ℝ) :=
  2^(n+1) * (3*(B + pairCost a (n+1) r A A))

theorem residue_nonneg (ha : 0 < a) (n r : ℕ) (pa : 0 ≤ A) (pb : 0 ≤ B) :
    0 ≤ residueCost a n r A B := by
  unfold residueCost pairCost productCost affineCost stretch
  positivity

theorem product_residue (ha : 0 < a) (h : Radius a z c β ρ) (w : ρ^L ≤ β)
    (le : L*m ≤ n+1)
    (e : PairExpansion a z β (n+1) A Z P Q) (f : PairExpansion a z β (n+1) A Y U V)
    (bw : Bound (window a) (n+1) W B) (eq : ∀ t ∈ window a, quad z β t • W t = mix (Z t) (Y t)) :
    Rational.Small β m (residueCost a n r A B) (realPart β P Q U V) (imagPart P Q U V) := by
  obtain ⟨g, bg, eg⟩ := e.product ha h.center.center f
  apply h.change (residue_nonneg ha n r e.total.jets.1 bw.jets.1) w _ le
  apply small_affine ha h (bw.sub bg)
  intro t ht
  rw [smul_sub, eq t ht, eg t ht, add_sub_cancel_left]

theorem pair_quotient (ha : 0 < a) (h : Radius a z c β ρ)
    (e : PairExpansion a z β m A Z P Q) (f : PairExpansion a z β m B Y U V) (k : 0 ≤ K)
    (small : Rational.Small β (m+3) K (realPart β P Q U V) (imagPart P Q U V)) :
    Bound (window a) m (quotient (quad z β) (fun t ↦ mix (Z t) (Y t)))
      (pairCost a m r A B + errorCost a m K) := by
  obtain ⟨g, bg, eg⟩ := e.product ha h.center.center f
  have rem := affine_error ha h.center.center h.pos k h.pos (h.imag.trans h.high)
    (fun _ _ ↦ le_max_left _ _) small
  apply transfer_bound ha (bg.add rem)
  · intro t ht
    exact (reciprocal_smooth z h.pos).contDiffAt.smul
      ((e.total.mix_bound f.total).smooth t ht)
  intro t ht
  dsimp only [quotient, reciprocal]
  rw [eg t ht, smul_add _ (quad z β t • g t), inv_smul_smul₀ (quad_pos z h.pos t).ne']

end Submersion.Interval.Fractions
