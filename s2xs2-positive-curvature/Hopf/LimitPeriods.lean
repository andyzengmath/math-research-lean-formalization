import Hopf.LimitAffine
import Hopf.LimitAngles
import Hopf.LimitMultiplicity

/-! # Recovery of the Cheeger parameter from two primitive angular periods -/

noncomputable section

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

private theorem rotate_diagonal (m : Vec) (s : ℝ) {u v : Vec} (h : Diagonal (u, v)) :
    Diagonal (spin m s u, spin m s v) := by
  change u = v ∨ u = -v at h
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (map_neg _ _)

private theorem diagonal_common_factor {u v w : Vec}
    (h : Diagonal (u, v)) (k : Diagonal (w, v)) : u = w ∨ u = -w := by
  change u = v ∨ u = -v at h
  change w = v ∨ w = -v at k
  rcases h with rfl | rfl <;> rcases k with rfl | rfl <;> simp

private theorem diagonal_speeds {q : E} {n : Vec} (hq : unitSphereProduct q)
    (hn : dot n n = 1) (hb : aligned n q) (he : Diagonal q) {x y : ℝ}
    (h : ∀ r : ℝ, Diagonal (angularLine q n x y r)) : x = y := by
  by_contra hne
  let r := (Real.pi / 2) / (x - y)
  have ht : -(r * y) + r * x = Real.pi / 2 := by
    rw [show -(r * y) + r * x = r * (x - y) by ring]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
  have undo (a : ℝ) (z : Vec) :
      spin n (-(r * y)) (spin n a z) = spin n (-(r * y) + a) z := by rw [spin_add]; rfl
  have back := rotate_diagonal n (-(r * y)) (h r)
  change Diagonal (spin n (-(r * y)) (spin n (r * x) q.1),
    spin n (-(r * y)) (spin n (r * y) q.2)) at back
  rw [undo, undo, ht, neg_add_cancel, spin_zero, ContinuousLinearMap.id_apply,
    spin_circle hn hq.1 hb.1] at back
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add] at back
  have ho : dot q.1 (cross n q.1) = 0 := (orbit_tangent q n).1
  rcases diagonal_common_factor back he with e | e
  · rw [e, hq.1] at ho
    norm_num at ho
  · have hneg : dot q.1 (-q.1) = -dot q.1 q.1 := by dsimp [dot]; ring
    rw [e, hneg, hq.1] at ho
    norm_num at ho

private theorem angular_return {p : E} {m : Vec} (hp : unitSphereProduct p) (hm : dot m m = 1)
    (ha : aligned m p) {a b : ℝ} (hb : b = a ∨ b = -a) (r : ℝ) :
    angularLine p m a b r = p ↔ ∃ k : ℤ, r * a = k * (2 * Real.pi) := by
  constructor
  · intro h
    exact (spin_period hm hp.1 ha.1 _).mp (congrArg Prod.fst h)
  · intro h
    apply Prod.ext ((spin_period hm hp.1 ha.1 _).mpr h)
    apply (spin_period hm hp.2 ha.2 _).mpr
    rcases hb with rfl | rfl
    · exact h
    · obtain ⟨k, hk⟩ := h
      exact ⟨-k, by rw [mul_neg, hk, Int.cast_neg, neg_mul]⟩

private theorem unit_speed_of_periods {p q : E} {m n : Vec}
    (hp : unitSphereProduct p) (hq : unitSphereProduct q) (hm : dot m m = 1)
    (hn : dot n n = 1) (ha : aligned m p) (hb : aligned n q) {b x y : ℝ}
    (hs : b = 1 ∨ b = -1) (ht : y = x ∨ y = -x)
    (h : ∀ r : ℝ, angularLine p m 1 b r = p ↔ angularLine q n x y r = q) : x ^ 2 = 1 := by
  apply period_scale
  intro r
  simpa only [mul_one] using (((angular_return hp hm ha hs r).symm.trans (h r)).trans
    (angular_return hq hn hb ht r))

private theorem metric_diagonal {t : ℝ} (ht : 0 ≤ t) {p : E} {m : Vec}
    (hp : unitSphereProduct p) (hm : dot m m = 1) (ha : aligned m p) (a b d : ℝ) :
    metric t p (torusVector p m a a) (torusVector p m b d) = a * (b + d) / (1 + 2*t) := by
  rw [metric_torusVector ht hp hm ha]
  ring

private theorem metric_antidiagonal {t : ℝ} (ht : 0 ≤ t) {p : E} {m : Vec}
    (hp : unitSphereProduct p) (hm : dot m m = 1) (ha : aligned m p) (a b d : ℝ) :
    metric t p (torusVector p m a (-a)) (torusVector p m b d) = a * (b - d) := by
  rw [metric_torusVector ht hp hm ha]
  have hd : 1 + 2*t ≠ 0 := by positivity
  field_simp
  ring

/-- Two primitive angular periods and the marked diagonal determine the scale and parameter. -/
theorem parameter_of_lines {s t c : ℝ} (hs : 0 < s) (ht : 0 < t) (hc : 0 < c)
    {p q : E} {m n : Vec} (hp : unitSphereProduct p) (hq : unitSphereProduct q)
    (hm : dot m m = 1) (hn : dot n n = 1) (ha : aligned m p) (hb : aligned n q)
    (hd : Diagonal p) (he : Diagonal q)
    (D : E →L[ℝ] E)
    (hg : ∀ u v, tangentAt p u → tangentAt p v → metric t q (D u) (D v) = c * metric s p u v)
    (hL : ∀ a b : ℝ, ∃ x y : ℝ,
      D (torusVector p m a b) = torusVector q n x y ∧
      (∀ r : ℝ, (angularLine p m a b r = p ↔ angularLine q n x y r = q)) ∧
      (∀ r : ℝ, Diagonal (angularLine p m a b r) → Diagonal (angularLine q n x y r))) :
    c = 1 ∧ s = t := by
  obtain ⟨x, y, hD, hP, hΔ⟩ := hL 1 1
  have hxy : x = y := diagonal_speeds hq hn hb he fun r ↦
    hΔ r (rotate_diagonal m (r * 1) hd)
  subst y
  have hx := unit_speed_of_periods hp hq hm hn ha hb (Or.inl rfl) (Or.inl rfl) hP
  obtain ⟨z, w, hE, hQ, _⟩ := hL 1 (-1)
  have plus := angular_tangent p m 1 1
  have minus := angular_tangent p m 1 (-1)
  have orth (u v : E) (hu : tangentAt p u) (hv : tangentAt p v) :
      metric t q (D u) (D v) = 0 ↔ metric s p u v = 0 := by
    rw [hg _ _ hu hv, mul_eq_zero]
    simp [hc.ne']
  have hpair := (orth _ _ plus minus).mpr (by simp [metric_diagonal hs.le hp hm ha])
  rw [hD, hE, metric_diagonal ht.le hq hn hb] at hpair
  have hzero : x * (z + w) = 0 := (div_eq_zero_iff.mp hpair).resolve_right
    (show 1 + 2*t ≠ 0 by positivity)
  have hxne : x ≠ 0 := by rintro rfl; norm_num at hx
  have hw : w = -z := by linarith only [(mul_eq_zero.mp hzero).resolve_left hxne]
  subst w
  have hz := unit_speed_of_periods hp hq hm hn ha hb (Or.inr rfl) (Or.inr rfl) hQ
  have hminus := hg _ _ minus minus
  rw [hE, metric_antidiagonal ht.le hq hn hb, metric_antidiagonal hs.le hp hm ha] at hminus
  have hscale : c = 1 := by nlinarith only [hminus, hz]
  refine ⟨hscale, ?_⟩
  have hplus := hg _ _ plus plus
  rw [hD, metric_diagonal ht.le hq hn hb, metric_diagonal hs.le hp hm ha,
    hscale, one_mul, one_mul, show x * (x + x) = 2 by nlinarith only [hx]] at hplus
  have hdt : 1 + 2*t ≠ 0 := by positivity
  have hds : 1 + 2*s ≠ 0 := by positivity
  field_simp at hplus
  linarith

end Hopf.Ambient.Cheeger.Parametric.Comparison
