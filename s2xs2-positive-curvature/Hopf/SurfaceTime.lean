import Hopf.SurfaceRegularity
import Hopf.TimeFactor

/-!
# Time dependence of the first surface acceleration

Along the first external direction the shear is zero. The change in the Christoffel
symbol then has a quadratic time factor before and after the external derivative.
-/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Surface

open Deformation

local instance : NormedAddCommGroup MetricDerivative := inferInstance
local instance : NormedSpace ℝ MetricDerivative := inferInstance

attribute [local irreducible] chartMetric gamma timeBlock lower

section Regularity

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {z : X}
    {t r : X → ℝ} {p u v : X → E}

private theorem smooth_symbol (ht : ContDiffAt ℝ ∞ t z) (hr : ContDiffAt ℝ ∞ r z)
    (hp : ContDiffAt ℝ ∞ p z) (hu : unitSphereProduct (p z)) (ha : Admissible (t z) (r z)) :
    ContDiffAt ℝ ∞ (fun y ↦ gamma (chartMetric (t y) (r y) (p y)) 0) z := by
  unfold gamma
  exact smooth_christoffel (smooth_chartMetric ht hr hp contDiffAt_const hu)
    (smooth_chartMetric_d ht hr hp contDiffAt_const hu) (chartMetric_positive ha hu).invertible

private theorem smooth_covariant_comp {P : Family} {q : X → Param}
    (hp : ContDiff ℝ ∞ (Function.uncurry P)) (ht : ContDiffAt ℝ ∞ t z)
    (hr : ContDiffAt ℝ ∞ r z) (hq : ContDiffAt ℝ ∞ q z) (x i j : Param)
    (hu : unitSphereProduct (P (q z) x)) (ha : Admissible (t z) (r z)) :
    ContDiffAt ℝ ∞ (fun y ↦ covariant (t y) (r y) (P (q y)) x i j) z := by
  have pair : ContDiffAt ℝ ∞ (fun y ↦ (q y,x)) z := hq.prodMk contDiffAt_const
  have hP := (hp.contDiffAt (x := (q z,x))).comp z pair
  have hd (a : Param) := (smooth_d_right (hp.contDiffAt (x := (q z,x))) a).comp z pair
  have hdd := (smooth_dd_right (hp.contDiffAt (x := (q z,x))) i j).comp z pair
  exact (smooth_proj hP hdd).add (((smooth_symbol ht hr hP hu ha).clm_apply (hd i)).clm_apply
    (hd j))

/-- The first external acceleration varies smoothly in time along any parameter direction. -/
theorem speed_smooth {P : Family} (hp : ContDiff ℝ ∞ (Function.uncurry P)) (hz : P 0 = belt)
    (x a i j : Param) : ContDiffAt ℝ ∞ (fun t ↦ speed t P x a i j) 0 := by
  have hu : unitSphereProduct (P 0 x) := hz.symm ▸ belt_unit x
  let f (t : ℝ) (q : Param) := covariant t q.2 (P q) x i j
  have h : ContDiffAt ℝ ∞ (Function.uncurry f) (0,0) :=
    smooth_covariant_comp (t := Prod.fst) (q := Prod.snd) (r := fun y : ℝ × Param ↦ y.2.2)
      hp contDiffAt_fst contDiffAt_snd.snd contDiffAt_snd x i j hu admissible_zero
  exact (h.fderiv (g := fun _ ↦ (0 : Param)) contDiffAt_const (by simp)).clm_apply
    contDiffAt_const

private def symbolFactor (t : ℝ) (p u v : E) : E :=
  (chartMetric t 0 p 0).inverse
    (lower (fderiv ℝ (timeBlock t p) 0) u v -
      timeBlock t p 0 (gamma (chartMetric 0 0 p) 0 u v))

private theorem symbol_time {t : ℝ} {p : E} (ha : Admissible t 0) (hp : unitSphereProduct p)
    (u v : E) :
    gamma (chartMetric t 0 p) 0 u v =
      gamma (chartMetric 0 0 p) 0 u v + t^2 • symbolFactor t p u v := by
  have hi := (chartMetric_positive ha hp).invertible
  have hi₀ := (chartMetric_positive admissible_zero hp).invertible
  have h (s : ℝ) (hs : (chartMetric s 0 p 0).IsInvertible) :
      chartMetric s 0 p 0 (gamma (chartMetric s 0 p) 0 u v) =
        lower (fderiv ℝ (chartMetric s 0 p) 0) u v := by
    unfold gamma
    exact christoffel_lower hs _ _ _
  have split (w : E) : chartMetric t 0 p 0 w = chartMetric 0 0 p 0 w +
      t^2 • timeBlock t p 0 w :=
    congrArg (fun A : Form ↦ A w) (chart_time t p 0)
  apply hi.injective
  rw [map_add, map_smul, symbolFactor, apply_inverse hi, h t hi, split, h 0 hi₀, lower_time t hp,
    smul_sub]
  abel

private theorem smooth_factor (ht : ContDiffAt ℝ ∞ t z) (hp : ContDiffAt ℝ ∞ p z)
    (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) (hx : unitSphereProduct (p z))
    (ha : Admissible (t z) 0) :
    ContDiffAt ℝ ∞ (fun y ↦ symbolFactor (t y) (p y) (u y) (v y)) z := by
  have hA := smooth_chartMetric (r := fun _ ↦ 0) (z := fun _ ↦ 0) ht contDiffAt_const hp
    contDiffAt_const hx
  have hI := (chartMetric_positive ha hx).invertible.contDiffAt_map_inverse.comp z hA
  have hB := smooth_timeBlock (z := fun _ ↦ 0) ht hp contDiffAt_const hx
  have hK := smooth_timeBlock_d (z := fun _ ↦ 0) ht hp contDiffAt_const hx
  have hR := smooth_symbol (t := fun _ ↦ 0) (r := fun _ ↦ 0) contDiffAt_const contDiffAt_const
    hp hx admissible_zero
  apply hI.clm_apply
  apply ContDiffAt.sub _ (hB.clm_apply ((hR.clm_apply hu).clm_apply hv))
  apply smooth_operator
  simp only [lower_apply]
  have hk' := hK.fst' (y := (0 : E))
  have hu' := hu.fst' (y := (0 : E))
  have hv' := hv.fst' (y := (0 : E))
  fun_prop

end Regularity

private def lineFactor (P : Family) (x i j : Param) (t s : ℝ) : E :=
  symbolFactor t (P (s,0) x) (d i (P (s,0)) x) (d j (P (s,0)) x)

private theorem smooth_lineFactor {P : Family} (hp : ContDiff ℝ ∞ (Function.uncurry P))
    (unit : ∀ q y, unitSphereProduct (P q y)) (x i j : Param) {t : ℝ} (ha : Admissible t 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (lineFactor P x i j)) (t,0) := by
  let k (z : ℝ × ℝ) : Param × Param := ((z.2,0),x)
  have hk : ContDiffAt ℝ ∞ k (t,0) := by dsimp [k]; fun_prop
  have hP := (hp.contDiffAt (x := (0,x))).comp (t,0) hk
  have hd (a : Param) := (smooth_d_right (hp.contDiffAt (x := (0,x))) a).comp (t,0) hk
  exact smooth_factor contDiffAt_fst hP (hd i) (hd j) (unit 0 x) ha

private theorem speed_line {t : ℝ} {P : Family} (ha : Admissible t 0)
    (hp : ContDiff ℝ ∞ (Function.uncurry P)) (hz : P 0 = belt) (x i j : Param) :
    d 1 (fun s : ℝ ↦ covariant t 0 (P (s,0)) x i j) 0 = speed t P x eU i j := by
  have h := (smooth_covariant ha (hp.contDiffAt (x := (0,x))) hz i j).differentiableAt (by simp)
  have hc := h.hasFDerivAt.comp (f := fun s : ℝ ↦ (s, (0 : ℝ))) 0
    (hasFDerivAt_prodMk_left (0 : ℝ) (0 : ℝ))
  exact DFunLike.congr_fun hc.fderiv (1 : ℝ)

/-- The change of the first external acceleration has a smooth quadratic time factor. -/
theorem speed_time {P : Family} (hp : ContDiff ℝ ∞ (Function.uncurry P))
    (unit : ∀ q y, unitSphereProduct (P q y)) (hz : P 0 = belt) (x i j : Param) :
    ∃ F : ℝ → E, ContDiffAt ℝ ∞ F 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
      speed t P x eU i j = speed 0 P x eU i j + t^2 • F t := by
  let f := lineFactor P x i j
  have hf {t : ℝ} (h : Admissible t 0) :
      ContDiffAt ℝ ∞ (Function.uncurry f) (t,0) := smooth_lineFactor hp unit x i j h
  refine ⟨fun t ↦ d 1 (f t) 0, ?_, ?_⟩
  · exact ((hf admissible_zero).fderiv (g := fun _ ↦ (0 : ℝ)) contDiffAt_const
      (by simp)).clm_apply contDiffAt_const
  obtain ⟨δ, hd, hadm⟩ := admissible_box
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with t ht
  have ha := hadm t 0 (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht)
    (by rwa [abs_zero])
  have he : (fun s : ℝ ↦ covariant t 0 (P (s,0)) x i j) =
      fun s ↦ covariant 0 0 (P (s,0)) x i j + t^2 • f t s := by
    funext s
    unfold covariant
    rw [symbol_time ha (unit (s,0) x)]
    exact (add_assoc _ _ _).symm
  have h₀ := (smooth_covariant admissible_zero (hp.contDiffAt (x := (0,x))) hz i j).comp
    (0 : ℝ) (f := fun s : ℝ ↦ (s,0)) (by fun_prop)
  have h₁ := (hf ha).comp (0 : ℝ) (f := fun s : ℝ ↦ (t,s)) (by fun_prop)
  rw [← speed_line ha hp hz, ← speed_line admissible_zero hp hz, he]
  exact DFunLike.congr_fun (((h₀.differentiableAt (by simp)).hasFDerivAt).fun_add
    ((h₁.differentiableAt (by simp)).hasFDerivAt.const_smul (t^2))).fderiv (1 : ℝ)

end Hopf.Ambient.Surface
