module

public import Submersion.Factorization.Compression.Tangent

/-!
# Differentiating a signed norm with a continuous unit direction

The chord identity uses the sum of the two endpoint directions.
Its denominator tends to two even when the vector vanishes.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Compression

open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {u v : ℝ → H} {h : ℝ → ℝ} {x : ℝ}

theorem chord {a b : H} (p : ‖a‖ = 1) (q : ‖b‖ = 1) (r s : ℝ) :
    ⟪a+b, r • a - s • b⟫_ℝ = (1 + ⟪a,b⟫_ℝ) * (r-s) := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_add_left,
    inner_add_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm b a, p, q]
  ring

theorem signed_slope (d : HasDerivAt v (deriv v x) x) (c : ContinuousAt u x)
    (p : ∀ᶠ t in 𝓝 x, ‖u t‖ = 1 ∧ v t = h t • u t) :
    HasDerivAt h ⟪u x, deriv v x⟫_ℝ x := by
  have ux := p.self_of_nhds
  have shift : Tendsto (fun t : ℝ ↦ x+t) (𝓝[≠] 0) (𝓝 x) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (continuous_const.add continuous_id).tendsto (0:ℝ) (f := fun t ↦ x+t)
  have a := c.tendsto.comp shift
  have cst : Tendsto (fun _ : ℝ ↦ u x) (𝓝[≠] 0) (𝓝 (u x)) := tendsto_const_nhds
  have den : Tendsto (fun t ↦ 1 + ⟪u (x+t),u x⟫_ℝ) (𝓝[≠] 0) (𝓝 2) := by
    have e := tendsto_const_nhds (x := (1 : ℝ)) |>.add (a.inner (𝕜 := ℝ) cst)
    rw [real_inner_self_eq_norm_sq, ux.1, one_pow, one_add_one_eq_two] at e
    exact e
  have num := (a.add cst).inner (𝕜 := ℝ) (hasDerivAt_iff_tendsto_slope_zero.mp d)
  have ratio := num.div den (by norm_num)
  have val : ⟪u x + u x,deriv v x⟫_ℝ / 2 = ⟪u x,deriv v x⟫_ℝ := by
    rw [inner_add_left]
    ring
  rw [val] at ratio
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply ratio.congr'
  filter_upwards [shift.eventually p, den.eventually (eventually_ne_nhds
    (by norm_num : (2:ℝ) ≠ 0))] with t ht ne
  change ⟪u (x+t) + u x, t⁻¹ • (v (x+t) - v x)⟫_ℝ / (1 + ⟪u (x+t),u x⟫_ℝ) =
    t⁻¹ • (h (x+t) - h x)
  rw [real_inner_smul_right, ht.2, ux.2, chord ht.1 ux.1, mul_left_comm,
    mul_div_cancel_left₀ _ ne, smul_eq_mul]

theorem flat_slope (d : HasDerivAt v 0 x) (z : v x = 0)
    (p : ∀ᶠ t in 𝓝 x, |h t| = ‖v t‖) : HasDerivAt h 0 x := by
  rw [hasDerivAt_iff_isLittleO] at d ⊢
  have e : h x = 0 := by simpa [z] using p.self_of_nhds
  refine Asymptotics.IsLittleO.of_bound fun r hr ↦ ?_
  filter_upwards [d.def hr, p] with t ht a
  simpa [e, z, Real.norm_eq_abs, a] using ht

end Submersion.Factorization.Compression
