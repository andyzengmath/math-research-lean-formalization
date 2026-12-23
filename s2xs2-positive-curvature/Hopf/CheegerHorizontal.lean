import Hopf.CheegerMetric
import Hopf.LiftSplitting

/-!
# Horizontal projection and the group metric

The rotation factor has coefficient 1/t in left angular coordinates.
Scaling the sphere components by the square root of 2t lets us use the same
moving derivative and total-space pairing as for the background at time 1/2.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

def upstairs (t : ℝ) (X Y : Total) : ℝ := dot6 X.1 Y.1 + t⁻¹ * dot X.2 Y.2

def projection (p : E) (X : Total) : E := X.1 + orbit p X.2

def horizontal (t : ℝ) (p u : E) : Total :=
  (primal t p u, t • orbitAdj p (primal t p u))

theorem projection_horizontal {t : ℝ} (ht : 0 ≤ t) (p u : E) :
    projection p (horizontal t p u) = u :=
  down_primal ht p u

theorem projection_kernel (p : E) (X : Total) :
    projection p X = 0 ↔ ∃ b, X = vertical p b := by
  constructor
  · intro h
    exact ⟨X.2, Prod.ext (eq_neg_of_add_eq_zero_left h) rfl⟩
  · rintro ⟨b,rfl⟩
    exact neg_add_cancel _

theorem upstairs_pos {t : ℝ} (ht : 0 < t) (X : Total) (hn : X ≠ 0) :
    0 < upstairs t X X := by
  by_cases h : X.1 = 0
  · have hr : X.2 ≠ 0 := fun e ↦ hn (Prod.ext h e)
    have hh := lt_of_le_of_ne (dot_self_nonneg X.2)
      (fun e ↦ hr ((dot_zero_iff _).mp e.symm))
    simpa [upstairs, h, dot6, show dot (0 : Vec) 0 = 0 by simp [dot]] using
      mul_pos (inv_pos.mpr ht) hh
  exact add_pos_of_pos_of_nonneg (dot6_self_pos _ h)
    (mul_nonneg (inv_pos.mpr ht).le (dot_self_nonneg _))

theorem upstairs_vertical {t : ℝ} (ht : 0 < t) (p : E) (X : Total) (b : Vec) :
    upstairs t X (vertical p b) = t⁻¹ * dot (X.2 - t • orbitAdj p X.1) b := by
  have he : dot6 X.1 (-orbit p b) = -dot b (orbitAdj p X.1) := by
    rw [← orbit_adjoint, dot6_comm]
    simp only [dot6, dot, Prod.fst_neg, Prod.snd_neg]
    ring
  have hd (v w : Vec) : dot (v - t • w) b = dot v b - t * dot b w := by
    simp [dot, smul_eq_mul]
    ring
  rw [upstairs, vertical, he, hd]
  field_simp
  ring

theorem horizontal_iff {t : ℝ} (ht : 0 < t) (p : E) (X : Total) :
    (∀ b, upstairs t X (vertical p b) = 0) ↔ X.2 = t • orbitAdj p X.1 := by
  simp_rw [upstairs_vertical ht]
  constructor
  · intro h
    exact sub_eq_zero.mp ((dot_zero_iff _).mp
      ((mul_eq_zero.mp (h _)).resolve_left (inv_ne_zero ht.ne')))
  · intro h b
    simp [h, dot]

theorem horizontal_unique {t : ℝ} (ht : 0 < t) {p u : E} {X : Total}
    (hh : ∀ b, upstairs t X (vertical p b) = 0) (h : projection p X = u) :
    X = horizontal t p u := by
  have hm := (horizontal_iff ht p X).mp hh
  have e : downMap t p X.1 = u := by rw [downMap_apply, ← hm]; exact h
  have f : X.1 = primal t p u := by rw [← e, primal_down ht.le]
  exact Prod.ext f (hm.trans (congrArg (fun w ↦ t • orbitAdj p w) f))

theorem horizontal_metric {t : ℝ} (ht : 0 < t) (p u v : E) :
    upstairs t (horizontal t p u) (horizontal t p v) = metric t p u v := by
  have e (a b : Vec) : dot (t • a) (t • b) = t ^ 2 * dot b a := by
    change dot (scale3 t a) (scale3 t b) = _
    rw [dot_scale_right, dot_comm, dot_scale_right, sq, mul_assoc]
  have f := downMap_pair t p (primal t p v) (primal t p u)
  rw [down_primal ht.le, dot6_comm, dot6_comm (primal t p v)] at f
  simp only [metric_apply, upstairs, horizontal, e, f]
  field_simp

def radius (t : ℝ) : ℝ := Real.sqrt (2 * t)

theorem radius_sq {t : ℝ} (ht : 0 ≤ t) : radius t ^ 2 = 2 * t :=
  Real.sq_sqrt (by positivity)

theorem radius_pos {t : ℝ} (ht : 0 < t) : 0 < radius t :=
  Real.sqrt_pos.mpr (by positivity)

def stretch (t : ℝ) (X : Total) : Total := (radius t • X.1, X.2)

theorem stretch_pair {t : ℝ} (ht : 0 < t) (X Y : Total) :
    pair (stretch t X) (stretch t Y) = 2 * t * upstairs t X Y := by
  have he (u v : E) : dot6 (radius t • u) (radius t • v) = 2 * t * dot6 u v := by
    change dot6 (scale6 (radius t) u) (scale6 (radius t) v) = _
    rw [dot6_scale_right, dot6_comm, dot6_scale_right, dot6_comm v, ← mul_assoc,
      ← sq, radius_sq ht.le]
  simp only [pair, stretch, he, upstairs]
  field_simp

theorem stretch_vertical (t : ℝ) (p : E) (b : Vec) :
    stretch t (vertical p b) = vertical (radius t • p) b := by
  ext <;> simp [stretch, vertical, orbit, cross, smul_eq_mul] <;> ring

end Hopf.Ambient.Cheeger.Parametric
