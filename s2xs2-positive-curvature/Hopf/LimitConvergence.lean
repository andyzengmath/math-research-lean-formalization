import Hopf.LimitUniform
import Hopf.LimitBounds

/-!
# Uniform comparison of intrinsic distances
-/

open Filter

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

variable {G H : E → Form} {δ : ℝ}

private theorem piece_rescale {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ p, unitSphereProduct p → ∀ v, tangentAt p v → H p v v ≤ k ^ 2 * G p v v)
    (x y : E) (r : ℝ) (hp : Piece G x y r) : Piece H x y (k * r) := by
  obtain ⟨hr, c, h₀, h₁, hc, hd, hspeed⟩ := hp
  refine ⟨mul_nonneg hk hr, c, h₀, h₁, hc, hd, ?_⟩
  intro s hs
  have hv := curve_tangent (Eventually.of_forall hc) (hd s).hasDerivAt
  rw [mul_pow]
  exact (h _ (hc s) _ hv).trans (mul_le_mul_of_nonneg_left (hspeed s hs) (sq_nonneg k))

private theorem trip_rescale {k : ℝ}
    (hp : ∀ x y r, Piece G x y r → Piece H x y (k * r))
    {x y : E} {r : ℝ} (h : Trip G x y r) : Trip H x y (k * r) := by
  induction h with
  | piece h => exact .piece (hp _ _ _ h)
  | join _ _ h₁ h₂ => rw [mul_add]; exact .join h₁ h₂

/-- Relative bounds on tangent vectors give square-root bounds on intrinsic distances. -/
theorem Near.distance_compare (h : Near G H δ) (hδ : 0 ≤ δ) (hd : δ < 1)
    (hG : Joined G) {x y : E} (hx : unitSphereProduct x) (hy : unitSphereProduct y) :
    Real.sqrt (1 - δ) * distance G x y ≤ distance H x y ∧
      distance H x y ≤ Real.sqrt (1 + δ) * distance G x y := by
  have hl : 0 < 1 - δ := sub_pos.mpr hd
  have hu : 0 < 1 + δ := by linarith
  have hf := piece_rescale (Real.sqrt_nonneg (1 + δ)) (G := G) (H := H) (by
    intro p hp v hv
    rw [Real.sq_sqrt hu.le]
    exact (h p hp v hv).2)
  have hb := piece_rescale (inv_nonneg.mpr (Real.sqrt_nonneg (1 - δ))) (G := H) (H := G) (by
    intro p hp v hv
    rw [inv_pow, Real.sq_sqrt hl.le, ← div_eq_inv_mul, le_div_iff₀' hl]
    exact (h p hp v hv).1)
  have hH : Joined H := by
    intro p q hp hq
    obtain ⟨r, hr⟩ := hG p q hp hq
    exact ⟨_, trip_rescale hf hr⟩
  refine ⟨(le_div_iff₀' (Real.sqrt_pos.mpr hl)).mp ?_,
    hG.compare (Real.sqrt_pos.mpr hu) id hf hx hy⟩
  rw [div_eq_inv_mul]
  exact hH.compare (inv_pos.mpr (Real.sqrt_pos.mpr hl)) id hb hx hy

/-- Relative convergence of tensors on tangent spaces gives uniform convergence of distances. -/
theorem distance_continuity {G : E → Form} {a b : ℝ} (h : Bounds G a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ H : E → Form, Near G H δ →
      ∀ x y, unitSphereProduct x → unitSphereProduct y →
        |distance H x y - distance G x y| < ε := by
  obtain ⟨K, hK, hdist⟩ := h.distance_le
  obtain ⟨D, hD, hdiam⟩ := (Metric.isBounded_iff_exists_ge 1).mp compact_product.isBounded
  have hM : 0 < K * D := mul_pos hK (zero_lt_one.trans_le hD)
  let δ := min (1 / 2 : ℝ) (ε / 2 / (K * D))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (half_pos hε) hM)
  have hd : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have htol : δ * (K * D) ≤ ε / 2 := (le_div_iff₀ hM).mp (min_le_right _ _)
  refine ⟨δ, hδ, ?_⟩
  intro H hH x y hx hy
  have hxy := (hdist x y hx hy).trans (mul_le_mul_of_nonneg_left (hdiam hx hy) hK.le)
  have hgap : δ * distance G x y < ε :=
    ((mul_le_mul_of_nonneg_left hxy hδ.le).trans htol).trans_lt (half_lt_self hε)
  obtain ⟨hl, hu⟩ := hH.distance_compare hδ.le hd h.joined hx hy
  have ls : 1 - δ ≤ Real.sqrt (1 - δ) := Real.le_sqrt_of_sq_le (by
    nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hd.le)])
  have us : Real.sqrt (1 + δ) ≤ 1 + δ := (Real.sqrt_le_left (by linarith)).mpr (by
    nlinarith only [hδ.le, sq_nonneg δ])
  have hn := distance_nonneg G x y
  have lower := (mul_le_mul_of_nonneg_right ls hn).trans hl
  have upper := hu.trans (mul_le_mul_of_nonneg_right us hn)
  exact abs_lt.mpr ⟨by linarith only [lower, hgap], by linarith only [upper, hgap]⟩

end Hopf.Ambient.Cheeger.Parametric.Comparison
