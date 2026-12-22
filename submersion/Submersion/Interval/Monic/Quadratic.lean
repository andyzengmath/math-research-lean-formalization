module

public import Submersion.Interval.Monic.Fitting

/-!
# Division by one conjugate quadratic with loss two

The constant is chosen before the root, its height above the real axis,
the Banach target or the dividend. The affine remainder is defined for
all real parameters.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local

theorem quadratic_division {a : ℝ} (ha : a ∈ Ioo (0:ℝ) (1/4)) (m : ℕ)
    {B : ℝ} (p : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (z b : ℝ), z ∈ box a → b ∈ Ioo (0:ℝ) a →
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (f : ℝ → V), Bound (box (2*a)) (m+2) f B →
      ∃ q r, Bound (box (2*a)) m q K ∧ Bound (box (2*a)) m r K ∧ Below 2 r ∧
        ∀ t ∈ box (2*a), f t = quad z b t • q t + r t := by
  let J := fitCost (m+2) B (m+2)
  let A := B + 2^(m+2) * quadCost (m+2) * J + linearCost (m+2) J
  let K := J + 2^m * recipCost m * A
  have pos : 0 ≤ J := fit_nonneg _ _ p
  refine ⟨max K (linearCost m J), ?_, ?_⟩
  · exact le_max_of_le_right (by unfold linearCost; positivity)
  intro z b hz hb V _ _ _ f bf
  obtain ⟨q, c, d, hq, hc, hd, zero⟩ := fit ha hz hb (m+2) bf
  let E := errorTerm z b f q c d
  have be : Bound (box (2*a)) (m+2) E A := error_bound ha hz hb bf hq hc hd
  let Q (t : ℝ) := q t + reciprocal z b t • E t
  have bq : Bound (box (2*a)) m Q K :=
    (hq.lower (by omega)).add (divide_residual ha hz hb be zero)
  refine ⟨Q, fun t ↦ c + (t-z) • d, bq.weaken (le_max_left _ _),
    (affine_bound ha hz m hc hd).weaken (le_max_right _ _), Below.affine c d z, ?_⟩
  intro t _
  rw [show Q t = q t + (quad z b t)⁻¹ • E t from rfl,
    smul_add, smul_inv_smul₀ (quad_pos z hb.1 t).ne']
  unfold E errorTerm
  rw [add_assoc, sub_add_cancel, add_comm, sub_add_cancel]

end Submersion.Interval.Local
