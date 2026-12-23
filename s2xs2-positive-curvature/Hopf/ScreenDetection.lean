import Hopf.AreaScreen

/-!
# Detecting vanishing areas at visible flags

Both sphere areas have a known radial line. The last two screen components detect
the rotation area modulo the fixed axis, and visibility detects its axial component.
-/

namespace Hopf.Ambient.Cheeger

private theorem dot_smul (x : Vec) (k : ℝ) (y : Vec) : dot x (k • y) = k * dot x y :=
  dot_scale_right k x y

/-- At least one of the two axial column sums is nonzero at an independent flag. -/
theorem axial_visible {p : E} {m : Vec} {a b c d : ℝ}
    (hp : unitSphereProduct p) (hm : dot m m = 1) (hd : a*d - b*c ≠ 0) :
    visible p m p (axial m a c) (axial m b d) := by
  refine ⟨by rw [hp.1]; exact one_ne_zero, by rw [hp.2]; exact one_ne_zero, ?_⟩
  change dot m (a • m + c • m) ≠ 0 ∨ dot m (b • m + d • m) ≠ 0
  simp only [← add_smul, dot_smul, hm, mul_one]
  by_contra! h
  exact hd (by linear_combination d * h.1 - c * h.2)

private theorem determinant_expansion (x u v w : Vec) :
    dot x (cross u v) • w =
      dot x w • cross u v + dot u w • cross v x + dot v w • cross x u := by
  ext <;> simp [cross, dot] <;> ring

private theorem tangent_cross_radial {q u v : Vec} (hq : dot q q = 1)
    (hu : dot q u = 0) (hv : dot q v = 0) : cross u v = dot q (cross u v) • q := by
  have he := determinant_expansion q u v q
  simpa only [dot_comm u q, dot_comm v q, hq, hu, hv, one_smul, zero_smul, add_zero]
    using he.symm

private theorem axis_of_two_tests {m x w : Vec} (hm : dot m m = 1) (hx : dot x x = 1)
    (ha : dot m x = 0) (hw : dot x w = 0) (hn : dot (cross m x) w = 0) :
    w = dot m w • m := by
  have hc : cross x (cross m x) = dot x x • m - dot m x • x := by
    ext <;> simp [cross, dot] <;> ring
  rw [hx, ha, one_smul, zero_smul, sub_zero] at hc
  simpa only [hc, hm, hw, hn, one_smul, zero_smul, add_zero] using
    determinant_expansion m x (cross m x) w

private theorem tested_multiple_zero {w m t : Vec} {k : ℝ}
    (hw : w = k • m) (ht : dot t m ≠ 0) (hz : dot t w = 0) : w = 0 := by
  rw [hw, dot_smul] at hz
  rw [hw, (mul_eq_zero.mp hz).resolve_right ht, zero_smul]

private theorem cross_perp (u v : Vec) : dot u (cross u v) = 0 ∧ dot v (cross u v) = 0 := by
  constructor <;> simp only [dot, cross] <;> ring

/-- Four scalar tests detect exact vanishing of the three areas throughout the visible locus. -/
theorem screen_zero_iff {p q A B : E} {m : Vec} (hp : unitSphereProduct p)
    (hm : dot m m = 1) (ha : aligned m p) (hq : unitSphereProduct q)
    (hA : tangentAt q A) (hB : tangentAt q B) (h : visible p m q A B) :
    let w : Total := ((cross A.1 B.1, cross A.2 B.2),
      (1/4 : ℝ) • cross (A.1 + A.2) (B.1 + B.2))
    screen p m w = 0 ↔ w = 0 := by
  let U := A.1 + A.2
  let V := B.1 + B.2
  let W := (1/4 : ℝ) • cross U V
  change screen p m ((cross A.1 B.1, cross A.2 B.2), W) = 0 ↔
    ((cross A.1 B.1, cross A.2 B.2), W) = (0 : Total)
  constructor
  · intro hs
    have h₁ : dot p.1 (cross A.1 B.1) = 0 := congrArg Prod.fst hs
    have h₂ : dot p.2 (cross A.2 B.2) = 0 := congrArg (fun y : Four ↦ y.2.1) hs
    have hx : dot p.1 W = 0 := congrArg (fun y : Four ↦ y.2.2.1) hs
    have hn : dot (cross m p.1) W = 0 := congrArg (fun y : Four ↦ y.2.2.2) hs
    have hW := axis_of_two_tests hm hp.1 ha.1 hx hn
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact tested_multiple_zero (tangent_cross_radial hq.1 hA.1 hB.1) h.1 h₁
    · exact tested_multiple_zero (tangent_cross_radial hq.2 hA.2 hB.2) h.2.1 h₂
    · obtain hu | hv := h.2.2
      · apply tested_multiple_zero hW (t := U)
        · rwa [dot_comm U m]
        · simp only [W, dot_smul, (cross_perp U V).1, mul_zero]
      · apply tested_multiple_zero hW (t := V)
        · rwa [dot_comm V m]
        · simp only [W, dot_smul, (cross_perp U V).2, mul_zero]
  · intro hz
    rw [hz, map_zero]

end Hopf.Ambient.Cheeger
