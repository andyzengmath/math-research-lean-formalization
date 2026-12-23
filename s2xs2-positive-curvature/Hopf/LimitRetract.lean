import Hopf.LimitUniform
import Hopf.LimitBounds
import Hopf.LimitAscoli

/-!
# Uniform bounds and the radial retraction
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

theorem cheeger_bounds {t : ℝ} (ht : 0 ≤ t) : ∃ a b, Bounds (metric t) a b := by
  obtain ⟨a,b,ha,hb,h⟩ := metric_bounds ht
  refine ⟨Real.sqrt a,Real.sqrt b,Real.sqrt_pos.mpr ha,Real.sqrt_pos.mpr hb,?_⟩
  intro p hp v _
  rw [mul_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  exact h p hp v

private def unitize (v : Vec) : Vec := (Real.sqrt (dot v v))⁻¹ • v

/-- Extend a map of the product to a neighborhood by normalizing both factors. -/
def retract (p : E) : E := (unitize p.1, unitize p.2)

variable {p : E}

theorem retract_fixed (hp : unitSphereProduct p) : retract p = p := by
  simp [retract, unitize, hp.1, hp.2]

theorem retract_smooth (hp : unitSphereProduct p) : ContDiffAt ℝ ∞ retract p := by
  have hs {x : Vec} (h : dot x x = 1) : ContDiffAt ℝ ∞ unitize x := by
    have hd := smooth_dot (x := x) contDiffAt_id contDiffAt_id
    exact ((hd.sqrt (by simp [h])).inv (by simp [h])).smul contDiffAt_id
  exact ((hs hp.1).comp p contDiffAt_fst).prodMk ((hs hp.2).comp p contDiffAt_snd)

theorem retract_unit (hp : unitSphereProduct p) :
    ∀ᶠ x in 𝓝 p, unitSphereProduct (retract x) := by
  have h {x : Vec} (hx : dot x x = 1) : ∀ᶠ v in 𝓝 x, dot (unitize v) (unitize v) = 1 := by
    have hd := (smooth_dot (x := x) contDiffAt_id contDiffAt_id).continuousAt
    filter_upwards [hd.eventually (lt_mem_nhds (show 0 < dot x x by rw [hx]; norm_num))]
      with v hv
    have eq (r : ℝ) : dot (r • v) (r • v) = r^2 * dot v v := by
      simp [dot]
      ring
    change 0 < dot v v at hv
    rw [unitize,eq, inv_pow,Real.sq_sqrt hv.le,inv_mul_cancel₀ hv.ne']
  exact (continuousAt_fst.eventually (h hp.1)).and (continuousAt_snd.eventually (h hp.2))

theorem Controlled.continuous_retract {f : E → E} {K : ℝ} (h : Controlled K f)
    (hp : unitSphereProduct p) : ContinuousAt (f ∘ retract) p := by
  rw [ContinuousAt,Function.comp_apply,retract_fixed hp,tendsto_iff_dist_tendsto_zero]
  have hr : Tendsto retract (𝓝 p) (𝓝 p) := by
    simpa only [retract_fixed hp] using (retract_smooth hp).continuousAt.tendsto
  have hk : Tendsto (fun x ↦ K * dist (retract x) p) (𝓝 p) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := K)).mul (tendsto_iff_dist_tendsto_zero.mp hr)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    ((retract_unit hp).mono fun x hx ↦ h _ _ hx hp) hk

end Hopf.Ambient.Cheeger.Parametric.Comparison
