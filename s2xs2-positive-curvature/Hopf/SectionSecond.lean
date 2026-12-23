import Hopf.HeightSecond
import Hopf.FrameHeight
import Hopf.EquatorVelocity

/-!
# Second variation on curves of actual frames

At an equatorial tangent frame the curvature is critical. Its second
derivative along an arbitrary smooth curve depends only on the velocity.
The unnormalized height estimate gives a lower bound for this derivative,
without differentiating a choice of orthonormal basis.
-/

noncomputable section
open Filter
open scoped ContDiff Topology
namespace Hopf.Ambient.Deformation
open Cheeger

attribute [local irreducible] sec sectionValue sectionGerm sectionHessian frameSpeed
  heightSq frameMass

theorem frame_second {t : ℝ} (ht : Admissible t 0) (hn : ∀ x : Frame ℝ, 0 ≤ sec t 0 x)
    {x : ℝ → Frame ℝ} (hx : FrameCurve x) (hz : heightSq (columns (x 0)) = 0) :
    let f := fun s ↦ sec t 0 (x s)
    deriv f 0 = 0 ∧ deriv (deriv f) 0 = sectionHessian t (x 0) (frameSpeed x) (frameSpeed x) := by
  have eq : (fun s ↦ sec t 0 (x s)) =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ sectionGerm t (x 0) (frameDifference x s) :=
    (frame_retraction hx).mono fun _ h ↦ (germ_value h t).symm
  have m : IsLocalMin (fun s ↦ sec t 0 (x s)) 0 :=
    Eventually.of_forall fun s ↦ (equatorial_zero ht hz).trans_le (hn (x s))
  obtain ⟨a, b, d⟩ := difference_curve hx
  refine ⟨m.deriv_eq_zero, ?_⟩
  rw [eq.deriv.deriv_eq,
    critical_curve_second (germ_smooth ht (x 0)) (equator_critical ht hn hz) a b,
    d.deriv, sectionHessian]

private theorem compare_second {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (ef : f 0 = 0) (eg : g 0 = 0) (h : ∀ᶠ s in 𝓝 (0 : ℝ), a * f s ≤ b * g s) :
    a * deriv (deriv f) 0 ≤ b * deriv (deriv g) 0 := by
  have m : IsLocalMin (fun s ↦ b * g s - a * f s) 0 := by
    filter_upwards [h] with s hs
    simpa only [ef, eg, mul_zero, sub_zero] using sub_nonneg.mpr hs
  have c := second_nonneg_min ((contDiffAt_const.mul hg).sub (contDiffAt_const.mul hf)) m
  have two (u : ℝ → ℝ) : iteratedDeriv 2 u = deriv (deriv u) := by
    rw [show 2 = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have le₂ : (2 : ℕ∞ω) ≤ ∞ := by simp
  rw [← two, iteratedDeriv_fun_sub ((contDiffAt_const.mul hg).of_le le₂)
    ((contDiffAt_const.mul hf).of_le le₂), iteratedDeriv_const_mul _ (hg.of_le le₂),
    iteratedDeriv_const_mul _ (hf.of_le le₂), two, two] at c
  exact sub_nonneg.mp c

theorem frame_second_lower {t β : ℝ} (ht : Admissible t 0)
    (hn : ∀ x : Frame ℝ, 0 ≤ sec t 0 x) (hb : 0 < β)
    (h : ∀ x : Frame ℝ, columns x ∈ normalFrames → heightBound t β x)
    {x : ℝ → Frame ℝ} (hx : FrameCurve x) (hz : heightSq (columns (x 0)) = 0) :
    β * t^4 * (2 * heightSq (frameSpeed x)) ≤
      (frameMass (columns (x 0)) + 1) * 18 * deriv (deriv (fun s ↦ sec t 0 (x s))) 0 := by
  let M := frameMass (columns (x 0)) + 1
  have c := (columns_smooth_iff x).mpr hx
  have sh := (heightSq_smooth _).comp 0 c
  have sf : ContDiffAt ℝ ∞ (fun s ↦ sec t 0 (x s)) 0 := by
    unfold sec
    exact smooth_sectionValue contDiffAt_const contDiffAt_const hx.1 hx.2.1 hx.2.2 ht
      (x 0).hp (x 0).independent
  have hm : ContinuousAt (fun s ↦ frameMass (columns (x s))) 0 :=
    (frameMass_continuous.continuousAt.comp c.continuousAt)
  have le : ∀ᶠ s in 𝓝 (0 : ℝ), β * t^4 * heightSq (columns (x s)) ≤ M * 18 * sec t 0 (x s) := by
    filter_upwards [hm.eventually_lt continuousAt_const (lt_add_one _)] with s hs
    rw [mul_assoc M]
    exact (height_unnormalized hb h (x s)).trans (mul_le_mul_of_nonneg_right hs.le
      (mul_nonneg (by norm_num) (hn _)))
  have k := compare_second (f := fun s ↦ heightSq (columns (x s))) sh sf hz
    (equatorial_zero ht hz) le
  rwa [height_second hx hz] at k

theorem hessian_lower {t β : ℝ} (ht : Admissible t 0)
    (hn : ∀ x : Frame ℝ, 0 ≤ sec t 0 x) (hb : 0 < β)
    (h : ∀ x : Frame ℝ, columns x ∈ normalFrames → heightBound t β x)
    {z : Frame ℝ} (hz : heightSq (columns z) = 0) {w : Columns} (hw : w ∈ frameSpace z) :
    β * t^4 * (2 * heightSq w) ≤
      (frameMass (columns z) + 1) * 18 * sectionHessian t z w w := by
  obtain ⟨x, hx, rfl, rfl⟩ := mem_frameSpace.mp hw
  rw [← (frame_second ht hn hx hz).2]
  exact frame_second_lower ht hn hb h hx hz

end Hopf.Ambient.Deformation
