import Hopf.Torus
import Hopf.RealMetric

/-!
# Reflection of the rotation metric and the torus normal block

Simultaneous equatorial reflection preserves the first deformation and exchanges the
parameters `r` and `-r` in the full metric and in the shear of the plane. On each great-circle
torus, the background pairs its angular and normal directions to zero.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient

private def polar (x : V3 ℝ) : V3 ℝ := (x.1, x.2.1, -x.2.2)

/-- The transformation of a cross product under the reflection of its two arguments. -/
private def axial (x : V3 ℝ) : V3 ℝ := (-x.1, -x.2.1, x.2.2)

/-- Simultaneous reflection in the equatorial plane in both factors. -/
def mirror : E →L[ℝ] E where
  toFun p := (polar p.1, polar p.2)
  map_add' u v := by ext <;> simp [polar, add_comm]
  map_smul' r u := by ext <;> simp [polar]
  cont := by unfold polar; fun_prop

private theorem mirror_fst (p : E) : (mirror p).1 = polar p.1 := rfl
private theorem mirror_snd (p : E) : (mirror p).2 = polar p.2 := rfl

theorem mirror_involutive : Function.Involutive mirror := by
  intro p
  ext <;> simp [mirror, polar]

private theorem zs_coord (p : E) : zs p = p.1.2.2 := by simp [zs, eC, dot]
private theorem zt_coord (p : E) : zt p = p.2.2.2 := by simp [zt, eC, dot]

/-- The fixed locus of the ambient involution is the simultaneous zero set of the heights. -/
theorem mirror_fixed_iff (p : E) : mirror p = p ↔ zs p = 0 ∧ zt p = 0 := by
  rw [zs_coord, zt_coord]
  constructor
  · intro h
    have hs := congrArg (fun w : E ↦ w.1.2.2) h
    have ht := congrArg (fun w : E ↦ w.2.2.2) h
    change -p.1.2.2 = p.1.2.2 at hs
    change -p.2.2.2 = p.2.2.2 at ht
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hs, ht⟩
    ext <;> simp [mirror, polar, hs, ht]

private theorem dot_polar (x y : V3 ℝ) : dot (polar x) (polar y) = dot x y := by
  simp [dot, polar]

private theorem dot_axial (x y : V3 ℝ) : dot (axial x) (axial y) = dot x y := by
  simp [dot, axial]

private theorem dot_polar_axial (x y : V3 ℝ) : dot (polar x) (axial y) = -dot x y := by
  simp only [dot, polar, axial]
  ring

private theorem dot_axial_polar (x y : V3 ℝ) : dot (axial x) (polar y) = -dot x y := by
  rw [dot_comm, dot_polar_axial, dot_comm y]

private theorem cross_polar (x y : V3 ℝ) : cross (polar x) (polar y) = axial (cross x y) := by
  ext <;> simp [cross, polar, axial] <;> ring

private theorem adj_mirror (p u : E) : orbitAdj (mirror p) (mirror u) = axial (orbitAdj p u) := by
  simp only [orbitAdj, mirror_fst, mirror_snd, cross_polar]
  ext <;> simp [add3, axial, add_comm]

private theorem denominator_mirror (p : E) : denominator (mirror p) = denominator p := by
  simp only [denominator, mirror_fst, mirror_snd, dot_polar]

theorem unitSphereProduct_mirror (p : E) (hp : unitSphereProduct p) :
    unitSphereProduct (mirror p) := by
  simpa only [unitSphereProduct, mirror_fst, mirror_snd, dot_polar] using hp

private theorem solve_mirror (p : E) (w : V3 ℝ) :
    solve3 (mirror p) (axial w) = axial (solve3 p w) := by
  simp only [solve3, mirror_fst, mirror_snd, dot_polar, dot_polar_axial, denominator_mirror]
  ext <;> simp only [scale3, add3, axial, polar] <;> ring

private theorem dot6_scale_first (s : ℝ) (x y : E) : dot6 (scale6 s x) y = s * dot6 x y := by
  rw [dot6_comm, dot6_scale_right, dot6_comm y]

private theorem star_mirror (p u v : E) : star (mirror p) (mirror u) (mirror v) = star p u v := by
  simp only [star, starOp, dot6_scale_first, dot6_sub_left, orbit_adjoint, adj_mirror, solve_mirror,
    dot_axial]
  simp only [dot6, mirror_fst, mirror_snd, dot_polar]

private theorem rhoX_mirror (e : V3 ℝ) (p u : E) :
    rhoX (polar e) (mirror p) (mirror u) = -rhoX e p u := by
  simp only [rhoX, mirror_fst, cross_polar, dot_axial_polar]

private theorem rhoY_mirror (e : V3 ℝ) (p u : E) :
    rhoY (polar e) (mirror p) (mirror u) = -rhoY e p u := by
  simp only [rhoY, mirror_snd, cross_polar, dot_axial_polar]

private theorem nuX_mirror (p u : E) : nuX (mirror p) (mirror u) = -nuX p u := by
  simp only [nuX, mirror_fst, mirror_snd, cross_polar, dot_axial_polar]

private theorem nuY_mirror (p u : E) : nuY (mirror p) (mirror u) = -nuY p u := by
  simp only [nuY, mirror_fst, mirror_snd, cross_polar, dot_axial_polar]

private theorem hLabel_mirror (e : V3 ℝ) (p u v : E) :
    hLabel (polar e) (mirror p) (mirror u) (mirror v) = hLabel e p u v := by
  simp only [hLabel, symProd, rhoX_mirror, rhoY_mirror, nuX_mirror, nuY_mirror, mirror_fst,
    mirror_snd, dot_polar]
  ring

private theorem kLabel_mirror (e : V3 ℝ) (p u v : E) :
    kLabel (polar e) (mirror p) (mirror u) (mirror v) = kLabel e p u v := by
  simp only [kLabel, symProd, rhoX_mirror, rhoY_mirror, mirror_fst, mirror_snd, dot_polar]
  ring

private theorem iota_mirror (p : E) : iota (mirror p) = mirror (iota p) := by
  ext <;> simp [mirror, iota, polar, scale3]

private theorem polar_eA : polar eA = eA := by simp [polar, eA]
private theorem polar_eB : polar eB = eB := by simp [polar, eB]

/-- Equatorial reflection preserves the first deformation throughout the ambient space. -/
theorem initial_mirror (t : ℝ) (p u v : E) :
    initial t (mirror p) (mirror u) (mirror v) = initial t p u v := by
  have hA := hLabel_mirror eA
  have hB := hLabel_mirror eB
  have kA := kLabel_mirror eA
  have kB := kLabel_mirror eB
  have ry := rhoY_mirror eA
  simp only [polar_eA, polar_eB] at hA hB kA kB ry
  simp [initial, iota_mirror, star_mirror, hA, hB, kA, kB, ry]

/-- The simultaneous reflection conjugates the rank-one shear to its opposite parameter. -/
theorem shear_mirror (r : ℝ) (p u : E) :
    shear (mirror p) (-r) (mirror u) = mirror (shear p r u) := by
  ext <;> simp [shear, lam, L, orbit, eB, eC, dot, cross, sub6, sub3, scale6, scale3,
    mirror, polar] <;> ring

private theorem initial_neg_right (t : ℝ) (p u v : E) :
    initial t p u (-v) = -initial t p u v := by
  simpa only [g_initial, neg_one_smul, neg_one_mul] using g_smul t 0 p u v (-1)

private theorem initial_neg_left (t : ℝ) (p u v : E) :
    initial t p (-u) v = -initial t p u v := by
  rw [initial_symm, initial_neg_right, initial_symm t p v]

private theorem dInitial_neg_dir (t : ℝ) (p w u v : E) :
    dInitial t p (-w) u v = -dInitial t p w u v := by
  simp only [dInitial, map_neg]

private theorem dInitial_neg_left (t : ℝ) (p w u v : E) :
    dInitial t p w (-u) v = -dInitial t p w u v := by
  simp only [dInitial, initial_neg_left]
  change fderiv ℝ (-(fun y ↦ initial t y u v)) p w = _
  rw [fderiv_neg]
  rfl

private theorem dInitial_neg_right (t : ℝ) (p w u v : E) :
    dInitial t p w u (-v) = -dInitial t p w u v := by
  simp only [dInitial, initial_neg_right]
  change fderiv ℝ (-(fun y ↦ initial t y u v)) p w = _
  rw [fderiv_neg]
  rfl

/-- Pulled-back ambient directional derivative, with the other arguments held fixed. -/
theorem dInitial_mirror (t : ℝ) (p : E) (hp : unitSphereProduct p) (w u v : E) :
    dInitial t (mirror p) (mirror w) (mirror u) (mirror v) = dInitial t p w u v := by
  let f : E → ℝ := fun y ↦ initial t y (mirror u) (mirror v)
  have heq : f ∘ mirror = fun z ↦ initial t z u v := funext (fun z ↦ initial_mirror t z u v)
  have hd := (denominator_pos _ (unitSphereProduct_mirror p hp)).ne'
  have hf : ContDiffAt ℝ ∞ f (mirror p) :=
    smooth_initial contDiffAt_const contDiffAt_id contDiffAt_const contDiffAt_const hd
  have hc := fderiv_comp p (hf.differentiableAt (by simp)) mirror.differentiableAt
  rw [heq, mirror.fderiv] at hc
  exact (DFunLike.congr_fun hc w).symm

private theorem L_mirror (p : E) : L (mirror p) = mirror (-(L p)) := by
  ext <;> simp [mirror, polar, L, eB, orbit, cross]

private theorem Eu_mirror (p : E) : Eu (mirror p) = mirror (Eu p) := by
  ext <;> simp [mirror, polar, Eu, eC, cross, zero3]

private theorem Ev_mirror (p : E) : Ev (mirror p) = mirror (Ev p) := by
  ext <;> simp [mirror, polar, Ev, eC, cross, zero3]

private theorem Ns_mirror (p : E) : Ns (mirror p) = mirror (-(Ns p)) := by
  ext <;> simp [mirror, polar, Ns, zs_coord, eC, sub3, scale3, zero3]

private theorem Nt_mirror (p : E) : Nt (mirror p) = mirror (-(Nt p)) := by
  ext <;> simp [mirror, polar, Nt, zt_coord, eC, sub3, scale3, zero3]

private theorem lowerL_mirror (t : ℝ) (p : E) (hp : unitSphereProduct p) (u n : E) :
    lowerL t (mirror p) (mirror u) (mirror (-n)) = lowerL t p u n := by
  simp only [lowerL, L_mirror, initial_mirror, dInitial_mirror t p hp, initial_neg_left,
    initial_neg_right, dInitial_neg_dir, dInitial_neg_left, dInitial_neg_right, neg_neg]

private theorem correction_mirror (p : E) : correction (mirror p) = correction p := by
  simp only [correction, mirror_fst, mirror_snd, dot_polar, cross_polar]
  have h (x : V3 ℝ) : dot eC (axial x) = dot eC x := by simp [dot, eC, axial]
  rw [h]

private theorem height_mirror (p : E) (a b : ℝ) :
    height (mirror p) a b = -height p a b := by
  simp only [height, zs_coord, zt_coord, mirror_fst, mirror_snd, polar]
  ring

private theorem lam_mirror (p u : E) : lam (mirror p) (mirror u) = lam p u := by
  simp [lam, mirror, polar, dot, eC, cross]

private theorem rhoYC_mirror (p u : E) : rhoY eC (mirror p) (mirror u) = rhoY eC p u := by
  simp [rhoY, mirror, polar, dot, eC, cross]

private theorem pTerm_mirror (t : ℝ) (p : E) (hp : unitSphereProduct p) (u v : E) :
    pTerm t (mirror p) (lowerL t (mirror p)) (mirror u) (mirror v) =
      -pTerm t p (lowerL t p) u v := by
  simp only [pTerm, duu, duv, dvv, symProd, lam_mirror, rhoYC_mirror, Eu_mirror, Ev_mirror,
    Ns_mirror, Nt_mirror, lowerL_mirror t p hp, correction_mirror, height_mirror]
  ring

private theorem qTerm_mirror (t : ℝ) (p u v : E) :
    qTerm t (mirror p) (mirror u) (mirror v) = qTerm t p u v := by
  have h : dot eA (mirror p).2 = dot eA p.2 := by simp [dot, eA, mirror, polar]
  simp only [qTerm, L_mirror, initial_mirror, initial_neg_left, initial_neg_right, neg_neg,
    h, lam_mirror]

/-- Reflection interchanges both signs of the second parameter on the product of unit spheres. -/
theorem g_mirror (t r : ℝ) (p : E) (hp : unitSphereProduct p) (u v : E) :
    g t (-r) (mirror p) (mirror u) (mirror v) = g t r p u v := by
  simp [g, deformed, initial_mirror, pTerm_mirror t p hp, qTerm_mirror]

private theorem cross_pairing (a b c d : V3 ℝ) :
    dot (cross a b) (cross c d) = dot a c * dot b d - dot a d * dot b c := by
  simp only [dot, cross]
  ring

/-- All four entries of the normal cometric block in the frame `(m,0), (0,m)`. -/
theorem cometric_torus_normal_entries (p : E) (m : V3 ℝ) (hp : unitSphereProduct p)
    (hm : dot m m = 1) (hx : dot m p.1 = 0) (hy : dot m p.2 = 0) :
    dot6 (m, zero3) (cometricOp p (m, zero3)) = 1 ∧
    dot6 (m, zero3) (cometricOp p (zero3, m)) = dot p.1 p.2 / 3 ∧
    dot6 (zero3, m) (cometricOp p (m, zero3)) = dot p.1 p.2 / 3 ∧
    dot6 (zero3, m) (cometricOp p (zero3, m)) = 1 := by
  have as₁ : orbitAdj p (m, zero3) = cross p.1 m := by
    ext <;> simp [orbitAdj, add3, cross, zero3]
  have as₂ : orbitAdj p (zero3, m) = cross p.2 m := by
    ext <;> simp [orbitAdj, add3, cross, zero3]
  have h₁ (x : V3 ℝ) : dot zero3 x = 0 := by simp [dot, zero3]
  have h₂ (x : V3 ℝ) : dot x zero3 = 0 := by simp [dot, zero3]
  simp only [cometric_pairing, as₁, as₂, cross_pairing]
  simp only [dot6, h₁, h₂, dot_comm p.1 m, dot_comm p.2 m, dot_comm p.2 p.1, hm, hp.1, hp.2, hx, hy]
  exact ⟨by ring, by ring, by ring, by ring⟩

private theorem angular_adj_axis (p : E) (m : V3 ℝ) (hp : unitSphereProduct p)
    (hx : dot m p.1 = 0) (hy : dot m p.2 = 0) (a b : ℝ) :
    orbitAdj p (torusVector p m a b) = scale3 (a+b) m := by
  have triple (x : V3 ℝ) (s : ℝ) (hunit : dot x x = 1) (hperp : dot m x = 0) :
      cross x (scale3 s (cross m x)) = scale3 s m := by
    calc
      _ = sub3 (scale3 (s * dot x x) m) (scale3 (s * dot m x) x) := by
        ext <;> simp only [sub3, scale3, cross, dot] <;> ring
      _ = _ := by ext <;> simp [scale3, sub3, hunit, hperp]
  simp only [orbitAdj, torusVector, triple _ _ hp.1 hx, triple _ _ hp.2 hy]
  ext <;> simp only [scale3, add3] <;> ring

private theorem solve_torus_axis (p : E) (m : V3 ℝ) (hx : dot m p.1 = 0)
    (hy : dot m p.2 = 0) (s : ℝ) : solve3 p (scale3 s m) = scale3 (s/4) m := by
  simp only [solve3, dot_scale_right, dot_comm p.1 m, dot_comm p.2 m, hx, hy, mul_zero,
    add_zero, zero_div]
  ext <;> simp [scale3, add3] <;> ring

/-- Every angular vector is orthogonal in the background metric to the full normal block. -/
theorem star_torus_normal (p : E) (m : V3 ℝ) (hp : unitSphereProduct p)
    (hx : dot m p.1 = 0) (hy : dot m p.2 = 0) (a b c d : ℝ) :
    star p (torusVector p m a b) (scale3 c m, scale3 d m) = 0 := by
  simp only [star, starOp, dot6_scale_first, dot6_sub_left, orbit_adjoint,
    angular_adj_axis p m hp hx hy, solve_torus_axis p m hx hy]
  have horth : dot6 (torusVector p m a b) (scale3 c m, scale3 d m) = 0 := by
    simp only [dot6, torusVector, scale3, cross, dot]
    ring
  have hrot : dot (scale3 ((a+b)/4) m) (orbitAdj p (scale3 c m, scale3 d m)) = 0 := by
    simp only [orbitAdj, add3, scale3, cross, dot]
    ring
  rw [horth, hrot]
  ring

end Hopf.Ambient
