import Hopf.LimitSpin
import Hopf.AreaRank
import Hopf.SurfaceAngle

/-!
# Angular coordinates and primitive periods on a great circle
-/

noncomputable section

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

/-- Rotation around a unit normal agrees with the oriented angular parametrization. -/
theorem spin_circle {m x : Vec} (hm : dot m m = 1) :
    (hx : dot x x = 1) → (h : dot m x = 0) → (s : ℝ) →
    spin m s x = Real.cos s • x + Real.sin s • cross m x := fun _ h s ↦ by
  have hd : cross m (cross m x) = -x := by
    have he : cross m (cross m x) = dot m x • m - dot m m • x := by
      ext <;> dsimp [cross, dot] <;> ring
    simpa [hm, h] using he
  let f (t : ℝ) := Real.cos t • x + Real.sin t • cross m x
  have hf (t : ℝ) : HasDerivAt f (infinitesimal m (f t)) t := by
    apply (((Real.hasDerivAt_cos t).smul_const x).add
      ((Real.hasDerivAt_sin t).smul_const (cross m x))).congr_deriv
    simp only [f, map_add, map_smul]
    change -Real.sin t • x + Real.cos t • cross m x =
      Real.cos t • cross m x + Real.sin t • cross m (cross m x)
    simp [hd, add_comm]
  have hz (t : ℝ) : HasDerivAt (fun r ↦ spin m (-r) (f r)) 0 t := by
    have hn := (spin_deriv m (-t)).scomp t (hasDerivAt_id' t).neg
    simpa [Function.comp_def] using hn.clm_apply (hf t)
  have he := is_const_of_deriv_eq_zero (fun t ↦ (hz t).differentiableAt)
    (fun t ↦ (hz t).deriv) s 0
  have hs := congrArg (spin m s) he
  change (spin m s).comp (spin m (-s)) (f s) = spin m s (spin m (-0) (f 0)) at hs
  simpa [← spin_add, spin_zero, f] using hs.symm

private theorem circle_dot (z x y : Vec) (a b : ℝ) :
    dot z (a • x + b • y) = a * dot z x + b * dot z y := by
  change dot z (add3 (scale3 a x) (scale3 b y)) = _
  rw [dot_add_right, dot_scale_right, dot_scale_right]

/-- Every unit vector normal to the axis is reached from any other one. -/
theorem spin_cover {m x y : Vec} (hm : dot m m = 1) (hx : dot x x = 1)
    (hy : dot y y = 1) (h : dot m x = 0) (k : dot m y = 0) :
    ∃ s : ℝ, spin m s x = y := by
  have he := orthogonal_expansion hm hx h k
  have hc := congrArg (dot y) he
  rw [circle_dot, dot_comm y x, dot_comm y (cross m x), hy] at hc
  obtain ⟨s, hcos, hsin⟩ := Surface.circle_angle (u := dot x y) (v := dot (cross m x) y)
    (by simpa only [sq] using hc)
  exact ⟨s, by simpa only [spin_circle hm hx h, hcos, hsin] using he⟩

/-- The stabilizer of a point of the great circle is exactly the integer periods. -/
theorem spin_period {m x : Vec} (hm : dot m m = 1) (hx : dot x x = 1)
    (h : dot m x = 0) (s : ℝ) :
    spin m s x = x ↔ ∃ n : ℤ, s = n * (2 * Real.pi) := by
  rw [spin_circle hm hx h]
  constructor
  · intro hs
    have ho : dot x (cross m x) = 0 := by dsimp [dot, cross]; ring
    have hc := congrArg (dot x) hs
    rw [circle_dot, hx, ho, mul_one, mul_zero, add_zero] at hc
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff s).mp hc
    exact ⟨n, hn.symm⟩
  · rintro ⟨n, rfl⟩
    have hs : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
      simpa only [zero_add, Real.sin_zero] using Real.sin_add_int_mul_two_pi 0 n
    simp [hs]

/-- A real dilation preserving the full integer-period condition has unit magnitude. -/
theorem period_scale {a : ℝ} (h : ∀ s : ℝ, (∃ n : ℤ, s = n * (2 * Real.pi)) ↔
    ∃ n : ℤ, s * a = n * (2 * Real.pi)) : a ^ 2 = 1 := by
  have ha : a ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := (h Real.pi).mpr ⟨0, by simp⟩
    have hc := (Real.cos_eq_one_iff Real.pi).mpr ⟨k, hk.symm⟩
    norm_num at hc
  let P := 2 * Real.pi
  have hp : P ≠ 0 := by dsimp [P]; positivity
  obtain ⟨n, hn⟩ := (h P).mp ⟨1, by simp [P]⟩
  have han : a = n := mul_left_cancel₀ hp (hn.trans (mul_comm (n : ℝ) P))
  obtain ⟨k, hk⟩ := (h (P / a)).mpr ⟨1, by simp [P, ha]⟩
  have hu : (n : ℝ) * k = 1 := by
    apply mul_left_cancel₀ hp
    calc
      P * ((n : ℝ) * k) = (k * P) * a := by rw [han]; ring
      _ = P := by rw [← hk, div_mul_cancel₀ _ ha]
      _ = P * 1 := (mul_one _).symm
  have hi : n * k = 1 := by exact_mod_cast hu
  rw [han]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hi with hn | hn <;> simp [hn]

end Hopf.Ambient.Cheeger.Parametric.Comparison
