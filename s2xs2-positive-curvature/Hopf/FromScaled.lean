import Hopf.Scaled

/-!
# Shared witnesses for the local coefficient estimates

The seam and displacement below witness the inequalities defining `Local` over the reals.
-/

namespace Hopf

private theorem within_of_square_bound {M u v y c : ℝ} (hM : 0 < M) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : (y-c)^2 ≤ M*(16*u^2 + 16*v^2)) : Within y c ((16 + 4*M)*(u+v)) := by
  have coeff : 16*M ≤ (16 + 4*M)^2 := by nlinarith only [sq_nonneg M, hM]
  have bound : (y-c)^2 ≤ ((16 + 4*M)*(u+v))^2 := calc
    (y-c)^2 ≤ M*(16*u^2 + 16*v^2) := h
    _ ≤ 16*M*(u+v)^2 := by nlinarith only [mul_nonneg (mul_nonneg hM.le hu) hv]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right coeff (sq_nonneg _)
  obtain ⟨hl, hr⟩ := abs_le_of_sq_le_sq' bound (by positivity)
  exact ⟨by linarith only [hl], by linarith only [hr]⟩

/-- The two scaled coefficient bounds provide one common witness for the local expansion data. -/
theorem local_of_scaled {M t b l i : ℝ} (hM : 0 < M) (ht : 0 < t)
    (h : Scaled M t b l i) : Local (1/2) (16 + 4*M) t b l i := by
  let d := Real.sqrt b / (2*t^2)
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hs : (2*t^2)*d = Real.sqrt b := by dsimp only [d]; field_simp [ht.ne']
  have hb : b = 4*t^4*d^2 := calc
    b = (Real.sqrt b)^2 := (Real.sq_sqrt (h.nonneg hM ht)).symm
    _ = _ := by rw [← hs]; ring
  have hl : l^2 ≤ M*(8*(t^4*d)^2 + 16*(d^2)^2) := by
    apply (mul_le_mul_iff_right₀ (pow_pos ht 8)).mp
    calc
      t^8*l^2 ≤ M*b*(2*t^12+b) := h.1
      _ = _ := by rw [hb]; ring
  have hi : (i-16*t^3)^2 ≤ M*((t^4)^2 + 4*d^2) := by
    apply (mul_le_mul_iff_right₀ (pow_pos ht 4)).mp
    calc
      t^4*(i-16*t^3)^2 ≤ M*(t^12+b) := h.2
      _ = _ := by rw [hb]; ring
  let z : Phase ℝ := ⟨1, 0, 1, 0, by norm_num, by norm_num⟩
  refine ⟨z, 0, d, d, 0, le_rfl, hd, by norm_num [z], by norm_num [z], ⟨by ring, ?_⟩, ?_, ?_⟩
  · change (1/2:ℝ)*0^2 + 9*t^4*(d^2*Profile.j 1 + 0^2*Profile.j (-1)) -
        (16 + 4*M)*t^5*d^2 ≤ b
    rw [(Profile.seamValues (R := ℝ)).1, hb]
    nlinarith only [show 0 ≤ (16 + 4*M)*t^5*d^2 by positivity,
      show 0 ≤ t^4*d^2 by positivity]
  · rw [Phase.tiltTerm_zero]
    simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add, add_zero]
    apply within_of_square_bound hM (mul_nonneg (by positivity) hd) (sq_nonneg d)
    rw [sub_zero]
    exact hl.trans (mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (t^4*d)]) hM.le)
  · rw [Phase.scalarTerm_eq, add_zero]
    apply within_of_square_bound hM (by positivity) hd
    exact hi.trans (mul_le_mul_of_nonneg_left (by
      nlinarith only [sq_nonneg (t^4), sq_nonneg d]) hM.le)

end Hopf
