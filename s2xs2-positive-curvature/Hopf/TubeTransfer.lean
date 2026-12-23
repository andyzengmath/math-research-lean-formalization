import Hopf.TransverseRegion
import Hopf.DisplacementMirror

/-!
# Uniform transfer in the full frame variables

At zero tilt and zero displacement each term in the scaled excess pairs
a vanishing covector with a vanishing vector. This gives a vanishing
differential even with respect to changes in the angular basis.
-/

noncomputable section
open Set Metric
open scoped ContDiff
namespace Hopf.Ambient.Deformation
open Cheeger

attribute [local irreducible] movingExcess backgroundHess responseDiff angularData

theorem smooth_tubeExcess (x : TubeData) (hx : x ∈ tubeRegion) :
    ContDiffAt ℝ ∞ (fun y : ℝ × TubeData ↦ tubeExcess y.1 y.2) (0,x) := by
  have hq : ContDiffAt ℝ ∞ (fun y : ℝ × TubeData ↦ angularData y.2.1 y.2.2.2.1) (0,x) :=
    (smooth_angularData _).comp _ (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd.snd.fst)
  have hp : unitSphereProduct (angularData x.1 x.2.2.1).1 := by
    rw [angularData]
    exact hx.1.1
  exact smooth_movingExcess hq contDiffAt_fst contDiffAt_snd.snd.snd.snd.fst
    contDiffAt_snd.snd.fst contDiffAt_snd.snd.snd.snd.snd hp (angular_usable hx.1 hx.2.2.1)
    (by simpa using admissible_zero) rfl

private theorem zero_pair {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {f : X → Columns →L[ℝ] ℝ} {b : X → Columns} {c : X → ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hb : ContDiffAt ℝ ∞ b x) (hc : ContDiffAt ℝ ∞ c x)
    (ef : f x = 0) (eb : b x = 0) :
    HasFDerivAt (fun y ↦ c y * f y (b y)) (0 : X →L[ℝ] ℝ) x := by
  have a : HasFDerivAt (fun y ↦ f y (b y)) (0 : X →L[ℝ] ℝ) x := by
    simpa [ef, eb] using (hf.differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hb.differentiableAt (by simp)).hasFDerivAt
  simpa [eb] using (hc.differentiableAt (by simp)).hasFDerivAt.fun_mul a

private theorem angular_response_fixed {z : Anchor} (hz : z ∈ anchors) {a : Four}
    (ha : a ∈ angularWindow) (he : tiltSq z = 0) {t : ℝ} (ht : Admissible t 0) :
    responseDiff t (angularData z a) 0 = 0 := by
  obtain ⟨x, e, u, v⟩ := angularData_frame hz ha
  have p : z.1 = x.p := by rw [angularData] at e; exact congrArg Prod.fst e
  have hp : aligned z.2 x.p := p ▸ (show aligned z.2 z.1 from hz.2.2)
  rw [e]
  apply responseDiff_fixed _ ht
  exact reflectColumns_fixed.mpr ⟨aligned_of_zero_tilt hz.2.1 he hp,
    aligned_of_zero_tilt hz.2.1 he u, aligned_of_zero_tilt hz.2.1 he v⟩

theorem tubeExcess_vanish {h : ℝ} {x : TubeData} (hx : x ∈ tubeRegion)
    (hw : tubeWeight x = 0) (ht : Admissible (h*x.2.2.2.1) 0) :
    tubeExcess h x = 0 ∧ fderiv ℝ (tubeExcess h) x = 0 := by
  obtain ⟨he, hv⟩ := (add_eq_zero_iff_of_nonneg
    (tilt_nonneg x.1) (sq_nonneg ‖x.2.1‖)).mp hw
  have hb := norm_eq_zero.mp (sq_eq_zero_iff.mp hv)
  let q := fun y : TubeData ↦ angularData y.1 y.2.2.1
  let b := fun y : TubeData ↦ y.2.1
  let k := fun y : TubeData ↦ y.2.2.2.1
  let u := fun y : TubeData ↦ (y.2.2.2.2.1*h^2) • b y
  let v := fun y : TubeData ↦ (y.2.2.2.2.2*h^2) • b y
  have sq : ContDiffAt ℝ ∞ q x :=
    (smooth_angularData _).comp x (contDiffAt_fst.prodMk contDiffAt_snd.snd.fst)
  have sb : ContDiffAt ℝ ∞ b x := contDiffAt_snd.fst
  have sk : ContDiffAt ℝ ∞ k x := contDiffAt_snd.snd.snd.fst
  have su : ContDiffAt ℝ ∞ u x :=
    (contDiffAt_snd.snd.snd.snd.fst.mul contDiffAt_const).smul sb
  have sv : ContDiffAt ℝ ∞ v x :=
    (contDiffAt_snd.snd.snd.snd.snd.mul contDiffAt_const).smul sb
  have hp : unitSphereProduct (q x).1 := by
    unfold q
    rw [angularData]
    exact hx.1.1
  have h0 : usable (q x) 0 := angular_usable hx.1 hx.2.2.1
  have hu : u x = 0 := by simp only [u, b, hb, smul_zero]
  have ev : v x = 0 := by simp only [v, b, hb, smul_zero]
  have H := smooth_backgroundHess sq su hp (by rwa [hu])
  have R := smooth_responseDiff (contDiffAt_const.mul sk) sq sv ht hp (by rwa [ev])
  have dH := zero_pair (H.clm_apply sb) sb (contDiffAt_const (c := (2047/4096 : ℝ)))
    (show backgroundHess (q x) (u x) (b x) = 0 by rw [show b x = 0 from hb, map_zero]) hb
  have dR := zero_pair R sb (sk.pow 2)
    (show responseDiff (h*k x) (q x) (v x) = 0 by
      rw [ev]
      exact angular_response_fixed hx.1 hx.2.2.1 he ht) hb
  have d := dH.fun_add dR
  rw [zero_add] at d
  have eq : tubeExcess h = fun y ↦
      2047/4096 * backgroundHess (q y) (u y) (b y) (b y) +
        (k y)^2 * responseDiff (h*k y) (q y) (v y) (b y) := by
    funext y
    rw [tubeExcess, movingExcess]
    dsimp only [q, k, b, u, v]
    ring
  rw [eq]
  exact ⟨by simp only [b, hb, map_zero, mul_zero, add_zero], d.fderiv⟩

theorem tubeExcess_uniform {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ h, |h| < d → ∀ x ∈ tubeRegion,
      |tubeExcess h x - tubeExcess 0 x| ≤ ε * tubeWeight x := by
  obtain ⟨d, hd, box⟩ := admissible_box
  apply quadratic_transfer tubeRegion compact_tubeRegion tubeWeight continuous_tubeWeight
    tube_near tubeExcess smooth_tubeExcess hd _ he
  intro h hh x hx hw
  have hk : |x.2.2.2.1| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact mem_closedBall_zero_iff.mp hx.2.2.2.1
  have lt : |h*x.2.2.2.1| < d := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hk).trans_lt hh
  exact tubeExcess_vanish hx hw (box _ _ lt (by rwa [abs_zero]))

end Hopf.Ambient.Deformation
