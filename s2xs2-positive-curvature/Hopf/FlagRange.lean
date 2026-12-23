import Hopf.FlagVelocity

/-!
# Range of the three area velocities

At an axial flag of nonzero coefficient determinant, the sphere area velocities
are independent radial vectors and the rotation area velocity is arbitrary in
the plane perpendicular to the axis.
-/

namespace Hopf.Ambient.Cheeger

private theorem dot_smul_r (x : Vec) (s : ℝ) (y : Vec) : dot x (s • y) = s * dot x y :=
  dot_scale_right s x y

private theorem dot_smul_l (s : ℝ) (x y : Vec) : dot (s • x) y = s * dot x y := by
  rw [dot_comm, dot_smul_r, dot_comm y x]

private theorem dot_sum (x y w : Vec) : dot x (y + w) = dot x y + dot x w :=
  dot_add_right x y w

private theorem dot_diff (x y w : Vec) : dot x (y - w) = dot x y - dot x w := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem dot_cross_self (m x : Vec) : dot m (cross m x) = 0 := by
  simp only [dot, cross]
  ring

private theorem axial_rate (m x y : Vec) (s t : ℝ) :
    crossRate (s • m) (t • m) x y = cross m (s • y - t • x) := by
  ext <;> simp [crossRate, cross] <;> ring

private theorem radial_rate {p m v x y : Vec} {s t : ℝ}
    (hp : dot p p = 1) (hm : dot m p = 0)
    (hx : dot v (s • m) + dot p x = 0) (hy : dot v (t • m) + dot p y = 0) :
    ∃ r : ℝ, crossRate (s • m) (t • m) x y = r • p := by
  let w := s • y - t • x
  have hw : dot p w = 0 := by
    simp only [w, dot_diff, dot_smul_r]
    simp only [dot_smul_r] at hx hy
    linear_combination s * hy - t * hx
  have hmp : dot p m = 0 := (dot_comm p m).trans hm
  have proj : dot p p • cross m w =
      dot p (cross m w) • p + dot p m • cross p w + dot p w • cross m p := by
    ext <;> simp [cross, dot] <;> ring
  refine ⟨dot p (cross m w), (axial_rate m x y s t).trans ?_⟩
  simpa only [hp, hw, hmp, one_smul, zero_smul, add_zero] using proj

/-- An inverse to multiplication by the determinant followed by crossing with the axis. -/
private noncomputable def preimage (k : ℝ) (m x : Vec) : Vec := (-k⁻¹) • cross m x

private theorem cross_preimage {k : ℝ} {m x : Vec} (hk : k ≠ 0)
    (hm : dot m m = 1) (hx : dot m x = 0) : k • cross m (preimage k m x) = x := by
  have triple : cross m (cross m x) = dot m x • m - dot m m • x := by
    ext <;> simp [cross, dot] <;> ring
  have sc (r : ℝ) (v : Vec) : cross m (r • v) = r • cross m v := by
    ext <;> simp [cross] <;> ring
  rw [preimage, sc, triple, hx, hm, zero_smul, one_smul, zero_sub, smul_smul]
  simp [hk]

private theorem preimage_radial {p x : Vec} (k : ℝ) (m : Vec) {r : ℝ}
    (hx : x = r • p) : dot p (preimage k m x) = 0 := by
  rw [hx, preimage, dot_smul_r]
  suffices dot p (cross m (r • p)) = 0 by rw [this, mul_zero]
  simp [dot, cross]
  ring

private theorem assembled (m X Y H : Vec) (a b c d : ℝ) :
    areaRate (axial m a c) (axial m b d) (c • X, (-a) • Y + c • H)
        (d • X, (-b) • Y + d • H) =
      (((a*d - b*c) • cross m X, (a*d - b*c) • cross m Y),
        (1/4 : ℝ) • ((a*d - b*c) • cross m X + (a*d - b*c) • cross m Y +
          (a*d - b*c) • cross m H)) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> dsimp only [areaRate, axial]
  · ext <;> simp [crossRate, cross] <;> ring
  · ext <;> simp [crossRate, cross] <;> ring
  · apply congrArg ((1/4 : ℝ) • ·)
    ext <;> simp [crossRate, cross] <;> ring

/-- The area velocities of the axial flag are exactly its transverse triples. -/
theorem areaRate_range {p : E} {m : Vec} {a b c d : ℝ}
    (hp : unitSphereProduct p) (hm : dot m m = 1) (ha : aligned m p) (hD : a*d - b*c ≠ 0)
    (z : Total) :
    (∃ dp dA dB : E, flagRate p (axial m a c) (axial m b d) dp dA dB ∧
      areaRate (axial m a c) (axial m b d) dA dB = z) ↔ transverse p m z := by
  constructor
  · rintro ⟨dp, dA, dB, ⟨_, hA, hB⟩, rfl⟩
    refine ⟨radial_rate hp.1 ha.1 hA.1 hB.1, radial_rate hp.2 ha.2 hA.2 hB.2, ?_⟩
    dsimp only [areaRate, axial]
    rw [dot_smul_r, ← add_smul, ← add_smul, axial_rate, dot_cross_self, mul_zero]
  · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩, hrot⟩
    let k := a*d - b*c
    let M := (4 : ℝ) • z.2 - z.1.1 - z.1.2
    let X := preimage k m z.1.1
    let Y := preimage k m z.1.2
    let H := preimage k m M
    have hX := preimage_radial k m hr
    have hY := preimage_radial k m hs
    have hR : dot m z.1.1 = 0 := by rw [hr, dot_smul_r, ha.1, mul_zero]
    have hS : dot m z.1.2 = 0 := by rw [hs, dot_smul_r, ha.2, mul_zero]
    have hM : dot m M = 0 := by
      simp only [M, dot_diff, dot_smul_r, hrot, hR, hS]
      ring
    let dp : E := (0, (-dot p.2 H) • m)
    have hdp : tangentAt p dp := by
      constructor
      · change dot p.1 (0 : Vec) = 0
        simp [dot]
      · change dot p.2 ((-dot p.2 H) • m) = 0
        rw [dot_smul_r, dot_comm p.2 m, ha.2, mul_zero]
    have tan (i j : ℝ) : tangentRate p (axial m i j) dp (j • X, (-i) • Y + j • H) := by
      constructor
      · change dot (0 : Vec) (i • m) + dot p.1 (j • X) = 0
        rw [dot_smul_r p.1, show dot p.1 X = 0 from hX, mul_zero, add_zero]
        simp [dot]
      · change dot ((-dot p.2 H) • m) (j • m) + dot p.2 ((-i) • Y + j • H) = 0
        rw [dot_smul_l, dot_smul_r, hm, dot_sum, dot_smul_r, dot_smul_r,
          show dot p.2 Y = 0 from hY]
        ring
    refine ⟨dp, _, _, ⟨hdp, tan a c, tan b d⟩, ?_⟩
    rw [assembled, cross_preimage hD hm hR, cross_preimage hD hm hS, cross_preimage hD hm hM]
    refine Prod.ext ?_ ?_
    · rfl
    · change (1/4 : ℝ) • (z.1.1 + z.1.2 + ((4 : ℝ) • z.2 - z.1.1 - z.1.2)) = z.2
      ext <;> simp

end Hopf.Ambient.Cheeger
