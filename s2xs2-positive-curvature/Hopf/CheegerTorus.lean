import Hopf.CheegerMetric
import Hopf.Torus

/-!
# The angular block of the Cheeger metric

At a pair on a common great circle, the two angular coordinates are coupled only
through their sum. The normal coordinate directions are orthogonal to this block.
-/

noncomputable section
namespace Hopf.Ambient.Cheeger.Parametric

private def alignedSpace (m : Vec) : Submodule ℝ E where
  carrier := {u | aligned m u}
  zero_mem' := by simp [aligned, dot]
  add_mem' {u v} hu hv :=
    ⟨(dot_add_right _ _ _).trans (by rw [hu.1, hv.1, add_zero]),
      (dot_add_right _ _ _).trans (by rw [hu.2, hv.2, add_zero])⟩
  smul_mem' a u hu :=
    ⟨(dot_scale_right _ _ _).trans (by rw [hu.1, mul_zero]),
      (dot_scale_right _ _ _).trans (by rw [hu.2, mul_zero])⟩

/-- The cometric preserves the common equatorial plane on all ambient vectors. -/
theorem down_aligned (t : ℝ) {m : Vec} {p u : E} (hp : aligned m p) (hu : aligned m u) :
    aligned m (downMap t p u) := by
  have axis (x : Vec) : dot m (cross (t • orbitAdj p u) x) = 0 := by
    have e : dot m (cross (t • orbitAdj p u) x) = t *
        (dot m u.1 * dot p.1 x - dot m p.1 * dot u.1 x +
          (dot m u.2 * dot p.2 x - dot m p.2 * dot u.2 x)) := by
      simp only [cross, dot, orbitAdj, add3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    simp [e, hu.1, hu.2, hp.1, hp.2]
  exact ⟨(dot_add_right _ _ _).trans (by rw [hu.1, orbit, axis, add_zero]),
    (dot_add_right _ _ _).trans (by rw [hu.2, orbit, axis, add_zero])⟩

/-- Restrict the invertible cometric to the finite-dimensional aligned subspace. -/
theorem primal_aligned {t : ℝ} (ht : 0 ≤ t) {m : Vec} {p u : E} (hp : aligned m p)
    (hu : aligned m u) : aligned m (primal t p u) := by
  let L : Module.End ℝ (alignedSpace m) :=
    (downMap t p).toLinearMap.restrict (fun _ hw ↦ down_aligned t hp hw)
  have hinj : Function.Injective L := by
    intro x y he
    apply Subtype.ext
    have h : downMap t p x = downMap t p y := congrArg Subtype.val he
    simpa only [primal_down ht] using congrArg (primal t p) h
  obtain ⟨v, e⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨u, hu⟩
  have hv : downMap t p v = u := congrArg Subtype.val e
  rw [← hv, primal_down ht]
  exact v.property

/-- The angular momenta of the two sphere factors add along the common axis. -/
theorem orbitAdj_torusVector {p : E} {m : Vec} (hp : unitSphereProduct p) (ha : aligned m p)
    (a b : ℝ) : orbitAdj p (torusVector p m a b) = (a + b) • m := by
  have moment (x : Vec) (hx : dot x x = 1) (hmx : dot m x = 0) (s : ℝ) :
      cross x (scale3 s (cross m x)) = s • m := by
    have h : cross x (scale3 s (cross m x)) =
        (s * dot x x) • m - (s * dot m x) • x := by
      ext <;> dsimp [dot, cross, scale3] <;> ring
    simpa [hx, hmx] using h
  change cross p.1 _ + cross p.2 _ = _
  simp only [torusVector]
  rw [moment _ hp.1 ha.1, moment _ hp.2 ha.2, add_smul]

theorem down_torusVector (t : ℝ) {p : E} {m : Vec} (hp : unitSphereProduct p)
    (ha : aligned m p) (a b : ℝ) :
    downMap t p (torusVector p m a b) =
      torusVector p m (a + t * (a + b)) (b + t * (a + b)) := by
  rw [downMap_apply, orbitAdj_torusVector hp ha]
  ext <;> dsimp [orbit, torusVector, scale3, cross] <;> ring

/-- Inverting the angular block subtracts the same multiple of the diagonal rotation
from both angular coefficients. -/
theorem primal_torusVector {t : ℝ} (ht : 0 ≤ t) {p : E} {m : Vec}
    (hp : unitSphereProduct p) (ha : aligned m p) (a b : ℝ) :
    primal t p (torusVector p m a b) = torusVector p m
      (a - t * (a + b) / (1 + 2*t)) (b - t * (a + b) / (1 + 2*t)) := by
  have hd : 1 + 2*t ≠ 0 := by positivity
  apply (downMap_invertible ht p).inverse_apply_eq.mpr
  rw [down_torusVector t hp ha]
  congr 1 <;> field_simp <;> ring

/-- The inverse changes an angular vector by one diagonal orbit direction. -/
theorem primal_torusVector_sub {t : ℝ} (ht : 0 ≤ t) {p : E} {m : Vec}
    (hp : unitSphereProduct p) (ha : aligned m p) (a b : ℝ) :
    primal t p (torusVector p m a b) =
      torusVector p m a b - (t * (a + b) / (1 + 2*t)) • orbit p m := by
  rw [primal_torusVector ht hp ha]
  ext <;> dsimp [torusVector, scale3, orbit] <;> ring

private theorem angular_dot {p : E} {m : Vec} (hp : unitSphereProduct p) (hm : dot m m = 1)
    (ha : aligned m p) (a b c d : ℝ) :
    dot6 (torusVector p m a b) (torusVector p m c d) = a*c + b*d := by
  have entry (x : Vec) (hx : dot x x = 1) (hmx : dot m x = 0) (r s : ℝ) :
      dot (scale3 r (cross m x)) (scale3 s (cross m x)) = r*s := by
    have h : dot (cross m x) (cross m x) = dot m m * dot x x - (dot m x)^2 := by
      dsimp [dot, cross]
      ring
    rw [dot_scale_right, dot_comm, dot_scale_right, h, hm, hx, hmx]
    ring
  exact congrArg₂ (· + ·) (entry _ hp.1 ha.1 a c) (entry _ hp.2 ha.2 b d)

theorem metric_torusVector {t : ℝ} (ht : 0 ≤ t) {p : E} {m : Vec} (hp : unitSphereProduct p)
    (hm : dot m m = 1) (ha : aligned m p) (a b c d : ℝ) :
    metric t p (torusVector p m a b) (torusVector p m c d) =
      ((1+t)*(a*c+b*d) - t*(a*d+b*c)) / (1+2*t) := by
  rw [metric_apply, primal_torusVector ht hp ha, angular_dot hp hm ha]
  have hd : 1 + 2*t ≠ 0 := by positivity
  field_simp
  ring

theorem metric_torus_entries {t : ℝ} (ht : 0 ≤ t) {p : E} {m : Vec} (hp : unitSphereProduct p)
    (hm : dot m m = 1) (ha : aligned m p) :
    metric t p (torusU p m) (torusU p m) = (1+t)/(1+2*t) ∧
    metric t p (torusU p m) (torusV p m) = -t/(1+2*t) ∧
    metric t p (torusV p m) (torusV p m) = (1+t)/(1+2*t) := by
  have u : torusVector p m 1 0 = torusU p m := by
    ext <;> simp [torusVector, torusU, scale3, zero3]
  have v : torusVector p m 0 1 = torusV p m := by
    ext <;> simp [torusVector, torusV, scale3, zero3]
  simp [← u, ← v, metric_torusVector ht hp hm ha]

/-- Every aligned vector is metric-orthogonal to the two normal coordinates. -/
theorem metric_normal_entries {t : ℝ} (ht : 0 ≤ t) {p u : E} {m : Vec} (ha : aligned m p)
    (hu : aligned m u) : metric t p u (m, 0) = 0 ∧ metric t p u (0, m) = 0 := by
  have h := primal_aligned ht ha hu
  have zero_dot (x : Vec) : dot x 0 = 0 := by simp [dot]
  simp [metric_apply, dot6, zero_dot, dot_comm _ m, h.1, h.2]

theorem metric_torus_normal {t : ℝ} (ht : 0 ≤ t) {p : E} {m : Vec} (ha : aligned m p)
    (a b : ℝ) : metric t p (torusVector p m a b) (m, 0) = 0 ∧
      metric t p (torusVector p m a b) (0, m) = 0 := by
  apply metric_normal_entries ht ha
  have h (x : Vec) : dot m (cross m x) = 0 := by dsimp [dot, cross]; ring
  simp [aligned, torusVector, dot_scale_right, h]

end Hopf.Ambient.Cheeger.Parametric
