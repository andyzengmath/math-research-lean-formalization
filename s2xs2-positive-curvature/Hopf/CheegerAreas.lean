import Hopf.CheegerFields
import Hopf.CheegerCorrespondence

/-!
# The three horizontal areas in transported coordinates

The first two area vectors agree with those at the reference parameter.
The rotation area vector acquires the factor (2t)². No choice of a normal axis
or division by the cross product of the base points is involved.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

theorem cross_homogeneous (a : ℝ) (u v : Vec) :
    cross (a • u) (a • v) = a ^ 2 • cross u v := by
  ext <;> simp [cross, smul_eq_mul] <;> ring

theorem crossSq_homogeneous (a : ℝ) (u v : Vec) :
    crossSq (a • u) (a • v) = a ^ 4 * crossSq u v := by
  rw [crossSq, cross_homogeneous]
  change dot (scale3 (a^2) _) (scale3 (a^2) _) = _
  rw [dot_scale_right, dot_comm, dot_scale_right, crossSq]
  ring

theorem stretch_areas {t : ℝ} (ht : 0 ≤ t) (X Y : Total) :
    areas (stretch t X) (stretch t Y) = (2 * t)^2 * areas X Y := by
  have e : radius t ^ 4 = (2 * t)^2 := by rw [← radius_sq ht]; ring
  simp only [areas, stretch, Prod.smul_fst, Prod.smul_snd, crossSq_homogeneous, e, mul_add]

theorem stretch_defect (t : ℝ) {X Y : Total} (hz : zeroCross X Y) :
    defect (stretch t X) (stretch t Y) = 0 := by
  simp [defect, orbitAdj, stretch, cross_homogeneous, hz.1, hz.2.1, hz.2.2, add3]

theorem horizontal_reference {t : ℝ} (ht : 0 ≤ t) {p : E} (hp : unitSphereProduct p) (u : E) :
    let X := lift p (downMap (1/2) p (primal t p u))
    horizontal t p u = (X.1, (2*t) • X.2) := by
  simp only [horizontal, lift_transport ht hp, smul_smul]
  rw [show 2*t*(1/2) = t by ring]

theorem areas_reference {t : ℝ} (ht : 0 ≤ t) (x : Frame ℝ) :
    let X := horizontal t x.p x.u
    let Y := horizontal t x.p x.v
    let y := reference ht x
    cross X.1.1 Y.1.1 = areaX y ∧ cross X.1.2 Y.1.2 = areaY y ∧
      cross X.2 Y.2 = (2*t)^2 • areaRot y := by
  simp only [horizontal_reference ht x.hp, cross_homogeneous, reference, transport,
    areaX, areaY, areaRot, and_self]

theorem horizontal_zero {t : ℝ} (ht : 0 < t) (x : Frame ℝ) :
    zeroCross (horizontal t x.p x.u) (horizontal t x.p x.v) ↔ OnTorus x := by
  have he : (2*t)^2 ≠ 0 := by positivity
  obtain ⟨ha, hb, hc⟩ := areas_reference ht.le x
  rw [← reference_flat ht.le x, ← background_zero_iff_torus, background_zero_iff_cross,
    zeroCross, ha, hb, hc, smul_eq_zero, or_iff_right he]
  rfl

theorem angular_area {t : ℝ} (ht : 0 ≤ t) (x : Frame ℝ) :
    let y := reference ht x
    crossSq (horizontal t x.p x.u).2 (horizontal t x.p x.v).2 =
      (2*t)^4 * dot (areaRot y) (areaRot y) := by
  simp only [horizontal_reference ht x.hp, crossSq_homogeneous]
  rfl

def rotation (t : ℝ) (x : Frame ℝ) : Vec := bracket (lifted t x.p) x.u x.v

def correction (t : ℝ) (x : Frame ℝ) : ℝ :=
  let V := vertical x.p (rotation t x)
  upstairs t V V

theorem correction_nonneg {t : ℝ} (ht : 0 < t) (x : Frame ℝ) : 0 ≤ correction t x := by
  let V := vertical x.p (rotation t x)
  by_cases h : V = 0
  · change 0 ≤ upstairs t V V
    simp [h, upstairs, dot6, dot]
  exact (upstairs_pos ht _ h).le

theorem vertical_pairing {t : ℝ} (ht : 0 < t) (x : Frame ℝ) (b : Vec) :
    2*t * upstairs t (vertical x.p (rotation t x)) (vertical x.p b) =
      2 * dot (defect (stretch t (horizontal t x.p x.u))
        (stretch t (horizontal t x.p x.v))) b := by
  have h := bracket_pair (submersion_data ht.le x.hp) x.u x.v b
  rw [sphereMap_center, lifted_center t x.hu, lifted_center t x.hv] at h
  rw [← stretch_pair ht, stretch_vertical, stretch_vertical]
  exact h

theorem zero_correction {t : ℝ} (ht : 0 < t) {x : Frame ℝ} (h : OnTorus x) :
    correction t x = 0 := by
  have eq := vertical_pairing ht x (rotation t x)
  rw [stretch_defect t ((horizontal_zero ht x).mpr h)] at eq
  apply (mul_eq_zero.mp _).resolve_left (by positivity : 2*t ≠ 0)
  exact eq.trans (by simp [dot])

end Hopf.Ambient.Cheeger.Parametric
