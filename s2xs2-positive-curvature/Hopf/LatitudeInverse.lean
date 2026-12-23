import Hopf.LatitudeRegion
import Hopf.LatitudeCalculus

/-!
# Recovering longitude and latitude velocities on the equatorial tube
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Latitude
open Surface
open Normal (Space)

private def longitudeRate (p w : V3 ℝ) : ℝ :=
  (-p.2.1 * w.1 + p.1 * w.2.1) / radiusSq p

private def latitudeRate (p w : V3 ℝ) : ℝ := w.2.2 / Real.sqrt (radiusSq p)

/-- Recover both longitude rates and both latitude rates from an ambient velocity. -/
def recover (p : E) : E →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ ((longitudeRate p.1 w.1, longitudeRate p.2 w.2),
        (latitudeRate p.1 w.1, latitudeRate p.2 w.2))
      map_add' := by
        intro u v
        ext <;> simp [longitudeRate, latitudeRate] <;> ring
      map_smul' := by
        intro a v
        ext <;> simp [longitudeRate, latitudeRate, smul_eq_mul] <;> ring }

private theorem rates_velocity (u z a b : ℝ) (hz : 0 < Real.cos z) :
    let p : V3 ℝ := (Real.cos z * Real.cos u, Real.cos z * Real.sin u, Real.sin z)
    longitudeRate p (sphereVelocity u z a b) = a ∧ latitudeRate p (sphereVelocity u z a b) = b := by
  dsimp only
  constructor
  · rw [longitudeRate, radius_circle]
    apply (div_eq_iff (pow_ne_zero 2 hz.ne')).2
    dsimp [sphereVelocity]
    linear_combination Real.cos z ^ 2 * a * Real.cos_sq_add_sin_sq u
  · rw [latitudeRate, radius_circle, Real.sqrt_sq hz.le]
    exact (div_eq_iff hz.ne').2 (mul_comm _ _)

theorem recover_chart {y : Space} (hy : inside y.2) (v : Space) :
    recover (chart y) (d v chart y) = v := by
  rw [chart_velocity]
  obtain ⟨hu, hs⟩ := rates_velocity y.1.1 y.2.1 v.1.1 v.2.1 hy.cos.1
  obtain ⟨hv, ht⟩ := rates_velocity y.1.2 y.2.2 v.1.2 v.2.2 hy.cos.2
  exact Prod.ext (Prod.ext hu hv) (Prod.ext hs ht)

private theorem smooth_rates {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {p w : X → V3 ℝ} (hp : ContDiffAt ℝ ∞ p x) (hw : ContDiffAt ℝ ∞ w x)
    (hr : 0 < radiusSq (p x)) :
    ContDiffAt ℝ ∞ (fun t ↦ longitudeRate (p t) (w t)) x ∧
      ContDiffAt ℝ ∞ (fun t ↦ latitudeRate (p t) (w t)) x := by
  have hR : ContDiffAt ℝ ∞ (fun t ↦ radiusSq (p t)) x :=
    (hp.fst.pow 2).add (hp.snd.fst.pow 2)
  exact ⟨((hp.snd.fst.neg.mul hw.fst).add (hp.fst.mul hw.snd.fst)).div hR hr.ne',
    hw.snd.snd.div (hR.sqrt hr.ne') (Real.sqrt_pos.2 hr).ne'⟩

theorem smooth_recover {p : E} (hp : visible p) : ContDiffAt ℝ ∞ recover p := by
  apply smooth_operator
  have h := contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := (p, (0 : E)))
  have ha := smooth_rates h.fst.fst h.snd.fst hp.1
  have hb := smooth_rates h.fst.snd h.snd.snd hp.2
  exact (ha.1.prodMk hb.1).prodMk (ha.2.prodMk hb.2)

end Hopf.Ambient.Latitude
