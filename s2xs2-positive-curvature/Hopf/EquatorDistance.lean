import Hopf.TorusFamily

/-!
# Compact anchors and distance to an equatorial torus

Reflect both sphere points to the plane perpendicular to the nearer signed vertical axis.
-/

noncomputable section

namespace Hopf.Ambient.Deformation

theorem prod_norm_sq {A B : Type*} [SeminormedAddCommGroup A] [SeminormedAddCommGroup B]
    (v : A × B) : ‖v‖ ^ 2 = max (‖v.1‖ ^ 2) (‖v.2‖ ^ 2) := by
  rw [Prod.norm_def, max_pow_of_nonneg (norm_nonneg _) (norm_nonneg _)]

theorem norm_sq_le_dot (u : V3 ℝ) : ‖u‖ ^ 2 ≤ dot u u := by
  simp only [prod_norm_sq, max_le_iff, Real.norm_eq_abs, sq_abs, dot]
  have h₁ := sq_nonneg u.1
  have h₂ := sq_nonneg u.2.1
  have h₃ := sq_nonneg u.2.2
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- The incidence and unit equations cut out a compact set of anchors. -/
theorem compact_anchors : IsCompact anchors := by
  apply (compact_product.prod (isCompact_closedBall (0 : V3 ℝ) 1)).of_isClosed_subset
  · unfold anchors unitSphereProduct
    repeat' apply IsClosed.and
    all_goals
      apply isClosed_eq _ continuous_const
      unfold dot
      fun_prop
  · rintro ⟨p, m⟩ ⟨hp, hm, _, _⟩
    refine ⟨hp, mem_closedBall_zero_iff.mpr ?_⟩
    have h := (norm_sq_le_dot m).trans_eq hm
    nlinarith

private theorem dot_sub_smul_sq (u v : V3 ℝ) (a : ℝ) :
    dot (u - a • v) (u - a • v) = dot u u - 2 * a * dot v u + a ^ 2 * dot v v := by
  simp [dot]
  ring

private theorem dot_sq_le_of_unit (u x : V3 ℝ) (hx : dot x x = 1) :
    dot u x ^ 2 ≤ dot u u := by
  have h := dot_self_nonneg (u - dot u x • x)
  rw [dot_sub_smul_sq, dot_comm x u, hx] at h
  nlinarith

/-- Reflect one sphere point through the plane normal to the sum of the two axes. -/
private theorem carry_to_axis {m n x : V3 ℝ} (hm : dot m m = 1) (hn : dot n n = 1)
    (hd : 0 ≤ dot m n) (hx : dot x x = 1) (hmx : dot m x = 0) :
    ∃ X : V3 ℝ, dot X X = 1 ∧ dot n X = 0 ∧ ‖x - X‖ ^ 2 ≤ 2 * dot (m - n) (m - n) := by
  let w := m + n
  let a := dot n x / (1 + dot m n)
  have hden : 0 < 1 + dot m n := by linarith
  have ha : a * (1 + dot m n) = dot n x := div_mul_cancel₀ _ hden.ne'
  have hnw : dot n w = 1 + dot m n := by
    change dot n (add3 m n) = _
    rw [dot_add_right, dot_comm n m, hn, add_comm]
  have hwx : dot w x = dot n x := by
    rw [dot_comm]
    change dot x (add3 m n) = _
    rw [dot_add_right, dot_comm x m, hmx, zero_add, dot_comm]
  have hww : dot w w = 2 * (1 + dot m n) := by
    calc
      dot w w = dot m m + 2 * dot m n + dot n n := by simp [dot, w]; ring
      _ = _ := by rw [hm, hn]; ring
  have hcx : dot n x ^ 2 ≤ dot (m - n) (m - n) := by
    have h := dot_sq_le_of_unit (m - n) x hx
    have he : dot (m - n) x = dot m x - dot n x := by simp [dot]; ring
    simpa [he, hmx] using h
  refine ⟨x - a • w, ?_, ?_, ?_⟩
  · rw [dot_sub_smul_sq, hww, hwx, hx, ← ha]
    ring
  · calc
      dot n (x - a • w) = dot n x - a * dot n w := by simp [dot]; ring
      _ = 0 := by rw [hnw, ha, sub_self]
  · rw [sub_sub_cancel]
    calc
      ‖a • w‖ ^ 2 ≤ dot (a • w) (a • w) := norm_sq_le_dot _
      _ = a ^ 2 * dot w w := by simp [dot]; ring
      _ = 2 * dot n x ^ 2 / (1 + dot m n) := by rw [hww]; dsimp [a]; field_simp
      _ ≤ 2 * dot n x ^ 2 := div_le_self (by positivity) (by linarith)
      _ ≤ _ := by linarith

/-- Every anchor admits an equatorial anchor within twice the square root of its squared tilt. -/
theorem equator_anchor {z : Anchor} (hz : z ∈ anchors) :
    ∃ q : Anchor, q ∈ anchors ∧ tiltSq q = 0 ∧ ‖z - q‖^2 ≤ 4 * tiltSq z := by
  obtain ⟨p, m⟩ := z
  obtain ⟨hp, hm, hx, hy⟩ := hz
  obtain ⟨n, hn, ht, hd, hsplit⟩ :
      ∃ n : V3 ℝ, dot n n = 1 ∧ tiltSq (p, n) = 0 ∧ 0 ≤ dot m n ∧
        dot m n ^ 2 + tiltSq (p, m) = 1 := by
    have hu : m.1 ^ 2 + m.2.1 ^ 2 + m.2.2 ^ 2 = 1 := by simpa [dot, sq] using hm
    by_cases h : 0 ≤ m.2.2
    · refine ⟨eC, ?_, ?_, ?_, ?_⟩ <;> simp [eC, eA, eB, dot, tiltSq, h]
      linarith
    · refine ⟨-eC, ?_, ?_, ?_, ?_⟩ <;> simp [eC, eA, eB, dot, tiltSq] <;> linarith
  have haxis : dot (m - n) (m - n) ≤ 2 * tiltSq (p, m) := by
    have he : dot (m - n) (m - n) = dot m m - 2 * dot m n + dot n n := by simp [dot]; ring
    rw [he, hm, hn]
    have ht0 := tilt_nonneg (p, m)
    have hle : dot m n ≤ 1 := by nlinarith
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hle)]
  obtain ⟨X, hX, hnx, hdx⟩ := carry_to_axis hm hn hd hp.1 hx
  obtain ⟨Y, hY, hny, hdy⟩ := carry_to_axis hm hn hd hp.2 hy
  refine ⟨((X, Y), n), ⟨⟨hX, hY⟩, hn, hnx, hny⟩, ht, ?_⟩
  rw [prod_norm_sq, prod_norm_sq]
  change max (max (‖p.1 - X‖ ^ 2) (‖p.2 - Y‖ ^ 2)) (‖m - n‖ ^ 2) ≤ _
  simp only [max_le_iff]
  have hm' := (norm_sq_le_dot (m - n)).trans haxis
  have ht0 := tilt_nonneg (p, m)
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

end Hopf.Ambient.Deformation
