import Hopf.FlatPlane
import Hopf.LiftMetric

/-!
# Horizontal lifts of torus planes

The same unit normal controls the angular components of both lifts.
-/

namespace Hopf.Ambient.Cheeger

private theorem dot_smul_vec (m q : Vec) (a : ℝ) : dot m (a • q) = a * dot m q :=
  dot_scale_right a m q

private theorem dot_diff_vec (m u v : Vec) : dot m (u - v) = dot m u - dot m v := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Two vectors in a unit normal's orthogonal plane have cross product along the normal. -/
private theorem cross_eq_normal {m u v : Vec} (hm : dot m m = 1)
    (hu : dot m u = 0) (hv : dot m v = 0) : cross u v = dot m (cross u v) • m := by
  have h : dot m m • cross u v =
      dot m (cross u v) • m + dot m u • cross m v + dot m v • cross u m := by
    ext <;> simp [cross, dot] <;> ring
  simpa only [hm, hu, hv, one_smul, zero_smul, add_zero] using h

private theorem adj_along_normal {m : Vec} (hm : dot m m = 1) {p u : E}
    (hp : aligned m p) (hu : aligned m u) : ∃ a : ℝ, orbitAdj p u = a • m := by
  refine ⟨dot m (cross p.1 u.1) + dot m (cross p.2 u.2), ?_⟩
  change cross p.1 u.1 + cross p.2 u.2 = _
  rw [add_smul]
  exact congrArg₂ (· + ·) (cross_eq_normal hm hp.1 hu.1) (cross_eq_normal hm hp.2 hu.2)

private theorem orbit_aligned (m : Vec) (a : ℝ) (p : E) : aligned m (orbit p (a • m)) := by
  constructor <;> simp [orbit, dot, cross] <;> ring

/-- Passing down from the two sphere components preserves the common great-circle plane. -/
theorem aligned_down {m : Vec} (hm : dot m m = 1) {p u : E}
    (hp : aligned m p) (hu : aligned m u) : aligned m (down p u) := by
  obtain ⟨a, ha⟩ := adj_along_normal hm hp hu
  rw [down, ha, smul_smul]
  have ho := orbit_aligned m (1/2 * a) p
  exact ⟨(dot_add_right _ _ _).trans (by rw [hu.1, ho.1, add_zero]),
    (dot_add_right _ _ _).trans (by rw [hu.2, ho.2, add_zero])⟩

private theorem lift_normal {m : Vec} (hm : dot m m = 1) {p u : E}
    (hp : aligned m p) (hu : aligned m u) : ∃ a : ℝ, (lift p u).2 = a • m := by
  obtain ⟨a, ha⟩ := adj_along_normal hm hp hu
  have h₁ : dot p.1 (a • m) = 0 := by rw [dot_smul_vec, dot_comm p.1, hp.1, mul_zero]
  have h₂ : dot p.2 (a • m) = 0 := by rw [dot_smul_vec, dot_comm p.2, hp.2, mul_zero]
  refine ⟨1/4 * a, ?_⟩
  change solve3 p (orbitAdj p u) = _
  rw [ha]
  simp only [solve3, h₁, h₂, mul_zero, add_zero, zero_div]
  ext <;> simp [add3, scale3] <;> ring

private theorem lift_aligned {m : Vec} {p u : E} (hu : aligned m u) {a : ℝ}
    (ha : (lift p u).2 = a • m) : aligned m (lift p u).1 := by
  change aligned m (u - orbit p (lift p u).2)
  rw [ha]
  have ho := orbit_aligned m a p
  exact ⟨(dot_diff_vec _ _ _).trans (by rw [hu.1, ho.1, sub_zero]),
    (dot_diff_vec _ _ _).trans (by rw [hu.2, ho.2, sub_zero])⟩

/-- The separate angular momenta of a lifted angular vector use the same axis. -/
theorem lift_flag_pair {m : Vec} (hm : dot m m = 1) {p u : E}
    (hp : aligned m p) (hu : aligned m u) :
    ∃ a c : ℝ, cross p.1 (lift p u).1.1 = a • m ∧ cross p.2 (lift p u).1.2 = c • m := by
  obtain ⟨_, h⟩ := lift_normal hm hp hu
  have hl := lift_aligned hu h
  exact ⟨_, _, cross_eq_normal hm hp.1 hl.1, cross_eq_normal hm hp.2 hl.2⟩

private theorem cross_eq_zero_of_two_normals {m q u v : Vec} (hm : dot m m = 1)
    (hq : dot q q = 1) (hmq : dot m q = 0) (hmu : dot m u = 0) (hmv : dot m v = 0)
    (hqu : dot q u = 0) (hqv : dot q v = 0) : cross u v = 0 := by
  have h : dot m (cross u v) = 0 := by
    conv_lhs => rw [cross_eq_normal hq hqu hqv]
    rw [dot_smul_vec, hmq, mul_zero]
  calc
    cross u v = dot m (cross u v) • m := cross_eq_normal hm hmu hmv
    _ = 0 := by rw [h, zero_smul]

/-- At a torus frame all three cross products of the horizontal lifts vanish. -/
theorem zero_of_torus (x : Frame ℝ) (ht : OnTorus x) :
    zeroCross (lift x.p x.u) (lift x.p x.v) := by
  obtain ⟨m, hm, hp, hu, hv⟩ := ht
  obtain ⟨a, ha⟩ := lift_normal hm hp hu
  obtain ⟨b, hb⟩ := lift_normal hm hp hv
  have au := lift_aligned hu ha
  have av := lift_aligned hv hb
  have tu := lift_tangent x.hu
  have tv := lift_tangent x.hv
  refine ⟨cross_eq_zero_of_two_normals hm x.hp.1 hp.1 au.1 av.1 tu.1 tv.1,
    cross_eq_zero_of_two_normals hm x.hp.2 hp.2 au.2 av.2 tu.2 tv.2, ?_⟩
  rw [ha, hb]
  ext <;> simp [cross] <;> ring

end Hopf.Ambient.Cheeger
