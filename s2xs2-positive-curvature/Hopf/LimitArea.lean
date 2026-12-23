import Hopf.CheegerHalf
import Hopf.CheegerTorus
import Hopf.LimitCalculus

/-!
# Marked length and area on a Cheeger torus

The angular basis vectors have period `2π` in each coordinate. The marked diagonal
has primitive velocity `(1, 1)` in this basis.
-/

noncomputable section

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

/-- Length of the marked diagonal over one angular period. -/
def markedLength (G : E → Form) (p : E) (m : Vec) : ℝ :=
  let u := torusVector p m 1 1
  2 * Real.pi * Real.sqrt (G p u u)

/-- Area of the period parallelogram in the two angular coordinates. -/
def angularArea (G : E → Form) (p : E) (m : Vec) : ℝ :=
  (2 * Real.pi) ^ 2 * Real.sqrt (areaSq (G p) (torusVector p m 1 0) (torusVector p m 0 1))

def markedRatio (G : E → Form) (p : E) (m : Vec) : ℝ :=
  markedLength G p m ^ 2 / angularArea G p m

theorem markedLength_metric {p : E} {m : Vec} {α t : ℝ} (ht : 0 ≤ t)
    (hp : unitSphereProduct p) (hm : dot m m = 1) (ha : aligned m p) :
    markedLength (α • metric t) p m = 2 * Real.pi * Real.sqrt (2 * α / (1 + 2*t)) := by
  unfold markedLength
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul, metric_torusVector ht hp hm ha]
  congr 2
  ring

/-- Gram determinant in the primitive coordinate basis, including constant rescaling. -/
theorem angular_areaSq {p : E} {m : Vec} {α t : ℝ} (ht : 0 ≤ t)
    (hp : unitSphereProduct p) (hm : dot m m = 1) (ha : aligned m p) :
    areaSq ((α • metric t) p) (torusVector p m 1 0) (torusVector p m 0 1) =
      α ^ 2 / (1 + 2*t) := by
  rw [Pi.smul_apply, areaSq_smul]
  simp only [areaSq, metric_torusVector ht hp hm ha]
  have hd : 1 + 2*t ≠ 0 := by positivity
  field_simp
  ring

theorem angularArea_metric {p : E} {m : Vec} {α t : ℝ} (ht : 0 ≤ t) (hα : 0 < α)
    (hp : unitSphereProduct p) (hm : dot m m = 1) (ha : aligned m p) :
    angularArea (α • metric t) p m = (2 * Real.pi) ^ 2 * (α / Real.sqrt (1 + 2*t)) := by
  rw [angularArea, angular_areaSq ht hp hm ha, Real.sqrt_div (sq_nonneg α), Real.sqrt_sq hα.le]

theorem marked_ratio {p : E} {m : Vec} {α t : ℝ} (ht : 0 ≤ t) (hα : 0 < α)
    (hp : unitSphereProduct p) (hm : dot m m = 1) (ha : aligned m p) :
    markedRatio (α • metric t) p m = 2 / Real.sqrt (1 + 2*t) := by
  have hd : 0 < 1 + 2*t := by positivity
  have hr : Real.sqrt (1 + 2*t) ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  have hper : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
  rw [markedRatio, markedLength_metric ht hp hm ha, angularArea_metric ht hα hp hm ha,
    mul_pow, Real.sq_sqrt (by positivity), mul_div_mul_left _ _ hper]
  calc
    _ = (2 * α / Real.sqrt (1 + 2*t) ^ 2) / (α / Real.sqrt (1 + 2*t)) := by
      rw [Real.sq_sqrt hd.le]
    _ = _ := by field_simp

/-- The numerical ratio determines the nonnegative Cheeger parameter. -/
theorem ratio_injOn : Set.InjOn (fun t : ℝ ↦ 2 / Real.sqrt (1 + 2*t)) (Set.Ici 0) := by
  intro t ht s hs h
  have ht' : 0 < 1 + 2*t := by linarith [Set.mem_Ici.mp ht]
  have hs' : 0 < 1 + 2*s := by linarith [Set.mem_Ici.mp hs]
  have he := (div_eq_div_iff (Real.sqrt_pos.2 ht').ne' (Real.sqrt_pos.2 hs').ne').mp h
  have hr : Real.sqrt (1 + 2*t) = Real.sqrt (1 + 2*s) := by linarith
  linarith [(Real.sqrt_inj ht'.le hs'.le).mp hr]

/-- The marked ratio agrees on two scaled backgrounds exactly when their parameters agree. -/
theorem marked_ratio_eq_iff {p q : E} {m n : Vec} {α β t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hα : 0 < α) (hβ : 0 < β)
    (hp : unitSphereProduct p) (hm : dot m m = 1) (ha : aligned m p)
    (hq : unitSphereProduct q) (hn : dot n n = 1) (hb : aligned n q) :
    markedRatio (α • metric t) p m = markedRatio (β • metric s) q n ↔ t = s := by
  rw [marked_ratio ht hα hp hm ha, marked_ratio hs hβ hq hn hb]
  exact ratio_injOn.eq_iff ht hs

theorem marked_ratio_half {p : E} {m : Vec} (hp : unitSphereProduct p)
    (hm : dot m m = 1) (ha : aligned m p) :
    markedRatio ((3/2 : ℝ) • metric (1/2)) p m = Real.sqrt 2 := by
  rw [marked_ratio (by norm_num) (by norm_num) hp hm ha]
  norm_num [Real.div_sqrt]

theorem marked_ratio_one {p : E} {m : Vec} (hp : unitSphereProduct p)
    (hm : dot m m = 1) (ha : aligned m p) :
    markedRatio ((1/2 : ℝ) • metric 1) p m = 2 / Real.sqrt 3 := by
  rw [marked_ratio (by norm_num) (by norm_num) hp hm ha]
  norm_num

end Hopf.Ambient.Cheeger.Parametric.Comparison
