import Hopf.CriticalCurves
import Hopf.TransverseEnergy

/-!
# Second-order estimates for moving area vectors

Compare the second derivatives of a quadratic quantity and a scalar majorant at
a common zero. All three area vectors may be estimated together.
-/

noncomputable section
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric
open Deformation

/-- At the origin, the Hessian of a nonnegative quadratic quantity recovers twice its value. -/
private theorem quadratic_estimate {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Q : X → ℝ) (hQ : ContDiffAt ℝ ∞ Q 0) (hn : ∀ v, 0 ≤ Q v)
    (hs : ∀ (t : ℝ) v, Q (t • v) = t^2 * Q v)
    {g : ℝ → ℝ} {b : ℝ → X} {K : ℝ} (hg : ContDiffAt ℝ ∞ g 0)
    (hb : ContDiffAt ℝ ∞ b 0) (eg : g 0 = 0) (eb : b 0 = 0)
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), Q (b s) ≤ K * g s) :
    2 * Q (deriv b 0) ≤ K * deriv (deriv g) 0 := by
  have ez : Q 0 = 0 := by simpa using hs 0 0
  have mQ : IsLocalMin Q 0 := Filter.Eventually.of_forall fun v ↦ ez.trans_le (hn v)
  let v := deriv b 0
  have line : ContDiffAt ℝ ∞ (fun t : ℝ ↦ t • v) 0 := by fun_prop
  have dl : deriv (fun t : ℝ ↦ t • v) 0 = v := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).deriv
  have hl := critical_curve_second hQ mQ.fderiv_eq_zero line (by simp)
  have lin : deriv (fun t : ℝ ↦ t^2 * Q v) = fun t ↦ 2*t*Q v := by
    funext t
    simp
  simp only [hs, lin, dl] at hl
  have d2 : deriv (deriv (fun s ↦ Q (b s))) 0 = 2 * Q v := by
    rw [critical_curve_second hQ mQ.fderiv_eq_zero hb eb, ← hl]
    simp
  have hbQ : ContDiffAt ℝ ∞ (fun s ↦ Q (b s)) 0 :=
    (show ContDiffAt ℝ ∞ Q (b 0) by simpa only [eb] using hQ).comp 0 hb
  have m : IsLocalMin (fun s ↦ K * g s - Q (b s)) 0 := by
    filter_upwards [h] with s hle
    simpa only [eg, eb, ez, mul_zero, sub_zero] using sub_nonneg.mpr hle
  have c := second_nonneg_min ((contDiffAt_const.mul hg).sub hbQ) m
  have two (u : ℝ → ℝ) : iteratedDeriv 2 u = deriv (deriv u) := by
    rw [show 2 = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have low : (2 : ℕ∞ω) ≤ ∞ := by simp
  rw [← two, iteratedDeriv_fun_sub ((contDiffAt_const.mul hg).of_le low) (hbQ.of_le low),
    iteratedDeriv_const_mul _ (hg.of_le low), two, two, d2] at c
  exact sub_nonneg.mp c

private theorem square_scale (t : ℝ) (v : Vec) :
    dot (t • v) (t • v) = t^2 * dot v v := by
  change dot (scale3 t v) (scale3 t v) = _
  rw [dot_scale_right, dot_comm, dot_scale_right, sq, mul_assoc]

/-- At a torus frame the full triple of area velocities satisfies the same estimate. -/
theorem triple_estimate {g : ℝ → ℝ} {x : ℝ → Frame ℝ} {K : ℝ}
    (hg : ContDiffAt ℝ ∞ g 0) (eg : g 0 = 0) (hx : FrameCurve x) (hz : OnTorus (x 0))
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), areaNormSq (areaTriple (x s)) ≤ K * g s) :
    2 * areaNormSq (areaSpeed x) ≤ K * deriv (deriv g) 0 := by
  obtain ⟨a, b, c⟩ := areas_smooth hx
  obtain ⟨za, zb, zc⟩ := zero_of_torus (x 0) hz
  have z : areaTriple (x 0) = 0 := Prod.ext (Prod.ext za zb) zc
  apply quadratic_estimate areaNormSq _ _ _ hg ((a.prodMk b).prodMk c) eg z h
  · unfold areaNormSq dot6 dot
    fun_prop
  · exact fun v ↦ add_nonneg
      (add_nonneg (dot_self_nonneg v.1.1) (dot_self_nonneg v.1.2)) (dot_self_nonneg v.2)
  · intro t v
    simp only [areaNormSq, dot6, Prod.smul_fst, Prod.smul_snd, square_scale, mul_add]

end Hopf.Ambient.Cheeger.Parametric
