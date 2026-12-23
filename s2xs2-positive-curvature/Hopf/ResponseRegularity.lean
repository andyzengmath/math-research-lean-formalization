import Hopf.TimeResponse

/-!
# Joint smoothness of the divided curvature difference

The chart, both generators and the time parameter can vary together.
The derivative at zero time is read from the smooth extension.
-/

noncomputable section
open Filter
open scoped ContDiff Topology
namespace Hopf.Ambient.Deformation

local instance : NormedAddCommGroup MetricDerivative := inferInstance
local instance : NormedSpace ℝ MetricDerivative := inferInstance

attribute [local irreducible] chartMetric timeBlock lower sectionValue gamma

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {t : X → ℝ} {p z u v : X → E}

theorem smooth_timeBlock_dd (ht : ContDiffAt ℝ ∞ t x) (hp : ContDiffAt ℝ ∞ p x)
    (hz : ContDiffAt ℝ ∞ z x) (hu : unitSphereProduct (p x)) :
    ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ (fderiv ℝ (timeBlock (t y) (p y))) (z y)) x := by
  let f := fun y ↦ fderiv ℝ (timeBlock (t y) (p y))
  have h : ContDiffAt ℝ ∞ (Function.uncurry f) (x, z x) :=
    smooth_timeBlock_d ht.fst' hp.fst' contDiffAt_snd hu
  exact h.fderiv hz (by simp)

theorem smooth_timeArea (ht : ContDiffAt ℝ ∞ t x) (hp : ContDiffAt ℝ ∞ p x)
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) (hx : unitSphereProduct (p x)) :
    ContDiffAt ℝ ∞ (fun y ↦ timeArea (t y) (p y) (u y) (v y)) x := by
  have hb := smooth_timeBlock (z := fun _ ↦ 0) ht hp contDiffAt_const hx
  have hA := smooth_chartMetric (t := fun _ ↦ 0) (r := fun _ ↦ 0) (z := fun _ ↦ 0)
    contDiffAt_const contDiffAt_const hp contDiffAt_const hx
  have hG := smooth_chartMetric (r := fun _ ↦ 0) (z := fun _ ↦ 0) ht contDiffAt_const hp
    contDiffAt_const hx
  have b := hb.clm_apply hu
  have a := hA.clm_apply hu
  have g := hG.clm_apply hv
  exact (((b.clm_apply hu).mul (g.clm_apply hv)).add
    ((a.clm_apply hu).mul ((hb.clm_apply hv).clm_apply hv))).sub
    ((b.clm_apply hv).mul (((hG.clm_apply hu).clm_apply hv).add (a.clm_apply hv)))

private theorem smooth_change {A : X → Form} {K : X → MetricDerivative} {H : X → MetricHessian}
    {R T : X → Connection} (ha : ContDiffAt ℝ ∞ A x) (hk : ContDiffAt ℝ ∞ K x)
    (hh : ContDiffAt ℝ ∞ H x) (hr : ContDiffAt ℝ ∞ R x) (ht : ContDiffAt ℝ ∞ T x)
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y ↦ numeratorChange (A y) (K y) (H y) (R y) (T y) (u y) (v y)) x := by
  simp only [numeratorChange, hessianPart, pairingChange, lower_apply]
  fun_prop

theorem smooth_timeNumerator (ht : ContDiffAt ℝ ∞ t x) (hp : ContDiffAt ℝ ∞ p x)
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) (hx : unitSphereProduct (p x))
    (ha : Admissible (t x) 0) :
    ContDiffAt ℝ ∞ (fun y ↦ timeNumerator (t y) (p y) (u y) (v y)) x := by
  have hg {s : X → ℝ} (hs : ContDiffAt ℝ ∞ s x) (h : Admissible (s x) 0) :
      ContDiffAt ℝ ∞ (fun y ↦ gamma (chartMetric (s y) 0 (p y)) 0) x := by
    unfold gamma
    exact smooth_christoffel
      (smooth_chartMetric hs contDiffAt_const hp contDiffAt_const hx)
      (smooth_chartMetric_d hs contDiffAt_const hp contDiffAt_const hx)
      (chartMetric_positive h hx).invertible
  exact smooth_change
    (smooth_timeBlock (z := fun _ ↦ 0) ht hp contDiffAt_const hx)
    (smooth_timeBlock_d (z := fun _ ↦ 0) ht hp contDiffAt_const hx)
    (smooth_timeBlock_dd (z := fun _ ↦ 0) ht hp contDiffAt_const hx)
    (hg (s := fun _ ↦ 0) contDiffAt_const admissible_zero) (hg ht ha) hu hv

theorem smooth_response (ht : ContDiffAt ℝ ∞ t x) (hp : ContDiffAt ℝ ∞ p x)
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) (hx : unitSphereProduct (p x))
    (hi : Independent (u x) (v x)) (ha : Admissible (t x) 0) :
    ContDiffAt ℝ ∞ (fun y ↦ response (t y) (p y) (u y) (v y)) x := by
  have dn : 0 < areaSq (chartMetric (t x) 0 (p x) 0) (u x) (v x) :=
    areaSq_pos _ (chartMetric_symm _ _ _ _) (@chartMetric_positive _ _ ha _ hx) _ _ hi
  have ag := smooth_chartMetric (r := fun _ ↦ 0) (z := fun _ ↦ 0) ht contDiffAt_const hp
    contDiffAt_const hx
  have ad : ContDiffAt ℝ ∞ (fun y ↦ areaSq (chartMetric (t y) 0 (p y) 0) (u y) (v y)) x := by
    unfold areaSq
    fun_prop
  have hs := smooth_sectionValue (t := fun _ ↦ 0) (r := fun _ ↦ 0) contDiffAt_const
    contDiffAt_const hp hu hv admissible_zero hx hi
  exact (contDiffAt_const.mul ((smooth_timeNumerator ht hp hu hv hx ha).sub
    (hs.mul (smooth_timeArea ht hp hu hv hx)))).div ad dn.ne'

end

attribute [local irreducible] response sec

theorem second_time (x : Frame ℝ) :
    let f := fun t : ℝ ↦ 18 * sec t 0 x
    deriv f 0 = 0 ∧ iteratedDeriv 2 f 0 = 2 * response 0 x.p x.u x.v := by
  let g := fun t : ℝ ↦ response t x.p x.u x.v
  have hg : ContDiffAt ℝ ∞ g 0 :=
    smooth_response contDiffAt_id contDiffAt_const contDiffAt_const contDiffAt_const x.hp
      x.independent admissible_zero
  obtain ⟨δ, hd, ha⟩ := admissible_box
  have e : (fun t : ℝ ↦ 18 * sec t 0 x) =ᶠ[𝓝 0]
      (fun t ↦ 18 * sec 0 0 x + t^2 * g t) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with t ht
    exact section_time (ha t 0 (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht)
      (by rwa [abs_zero])) x
  have k := hg.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have h (n : ℕ) (hn : n ≤ 2) := iteratedDeriv_fun_mul (n := n)
    (show ContDiffAt ℝ (n : ℕ∞ω) (fun s : ℝ ↦ s^2) 0 by fun_prop)
    (k.of_le (by exact_mod_cast hn))
  dsimp only
  rw [← iteratedDeriv_one, e.iteratedDeriv_eq 1, e.iteratedDeriv_eq 2,
    iteratedDeriv_const_add (n := 1) (f := fun t ↦ t^2 * g t) (by decide),
    iteratedDeriv_const_add (n := 2) (f := fun t ↦ t^2 * g t) (by decide),
    h 1 (by decide), h 2 (by decide)]
  norm_num [Finset.sum_range_succ, iteratedDeriv_pow, Nat.descFactorial, Nat.choose, g]

end Hopf.Ambient.Deformation
