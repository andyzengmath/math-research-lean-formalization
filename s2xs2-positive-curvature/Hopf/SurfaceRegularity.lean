import Hopf.SurfaceRates
import Hopf.SurfaceSection
import Hopf.SurfaceLatitude
import Hopf.SurfaceLower
import Hopf.Equator

/-!
# The first acceleration of a family of immersions

The base surface is the product of the two equatorial circles. In the
external parameters the first component moves the graph and the second
component shears the metric.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Surface

abbrev Family := Param → Param → E

def metricOn (t : ℝ) (P : Family) (i j q y : Param) : ℝ :=
  induced t q.2 (P q) i j y

def speed (t : ℝ) (P : Family) (x a i j : Param) : E :=
  d a (fun q ↦ covariant t q.2 (P q) x i j) 0

def entryRate (t : ℝ) (P : Family) (a b i j y : Param) : ℝ :=
  d a (d b (fun q ↦ metricOn t P i j q y)) 0

def speedPair (A : Form) (U V : Param → Param → E) : ℝ :=
  A (U eU eV) (V eU eV) + A (V eU eV) (U eU eV) -
    (A (U eU eU) (V eV eV) + A (V eU eU) (U eV eV))

variable {t : ℝ} {P : Family} {x : Param}

attribute [local irreducible] chartMetric gForm g

theorem fixed_angle {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Param × Param → V} (h : ContDiffAt ℝ ∞ F (0,x)) :
    ContDiffAt ℝ ∞ (fun q ↦ F (q,x)) 0 :=
  h.comp 0 (f := fun q ↦ (q,x)) (by fun_prop)

theorem fixed_parameter {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Param × Param → V} (h : ContDiffAt ℝ ∞ F (0,x)) :
    ContDiffAt ℝ ∞ (fun y ↦ F (0,y)) x :=
  h.comp x (f := fun y ↦ ((0 : Param),y)) (by fun_prop)

theorem smooth_metricOn (hp : ContDiffAt ℝ ∞ (Function.uncurry P) (0,x))
    (hz : P 0 = belt) (t : ℝ) (i j : Param) :
    ContDiffAt ℝ ∞ (Function.uncurry (metricOn t P i j)) (0,x) := by
  have den := (denominator_pos _ (belt_unit x)).ne'
  rw [← hz] at den
  exact smooth_g contDiffAt_const contDiffAt_fst.snd hp (smooth_d_right hp i)
    (smooth_d_right hp j) den

theorem smooth_covariant (ht : Admissible t 0)
    (hp : ContDiffAt ℝ ∞ (Function.uncurry P) (0,x))
    (hz : P 0 = belt) (i j : Param) :
    ContDiffAt ℝ ∞ (fun q ↦ covariant t q.2 (P q) x i j) 0 := by
  have h : unitSphereProduct (P 0 x) := hz.symm ▸ belt_unit x
  have h0 : ContDiffAt ℝ ∞ (fun q ↦ P q x) 0 := fixed_angle hp
  have hA : ContDiffAt ℝ ∞ (fun q : Param ↦ chartMetric t q.2 (P q x) 0) 0 :=
    smooth_chartMetric contDiffAt_const contDiffAt_snd h0 contDiffAt_const h
  have hC : ContDiffAt ℝ ∞ (fun q : Param ↦ fderiv ℝ (chartMetric t q.2 (P q x)) 0) 0 :=
    smooth_chartMetric_d contDiffAt_const contDiffAt_snd h0 contDiffAt_const h
  have hg := smooth_christoffel hA hC (chartMetric_positive ht h).invertible
  exact (smooth_proj h0 (fixed_angle (smooth_dd_right hp i j))).add
    ((hg.clm_apply (fixed_angle (smooth_d_right hp i))).clm_apply
      (fixed_angle (smooth_d_right hp j)))

theorem smooth_surfaceArea (hp : ContDiffAt ℝ ∞ (Function.uncurry P) (0,x))
    (hz : P 0 = belt) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun q ↦ surfaceArea t q.2 (P q) x) 0 := by
  have sm (i j : Param) := fixed_angle (smooth_metricOn hp hz t i j)
  simp only [surfaceArea, areaSq, gForm_apply]
  exact ((sm eU eU).mul (sm eV eV)).sub ((sm eU eV).pow 2)

theorem surfaceArea_belt (t : ℝ) (x : Param) : surfaceArea t 0 belt x = 9/8 := by
  obtain ⟨a,b,c⟩ := initial_equator_entries t (belt x) (belt_unit x) (zs_belt x) (zt_belt x)
  simp only [surfaceArea, areaSq, d_eU_belt, d_eV_belt, gForm_apply, g_initial, a, b, c]
  norm_num

theorem covariant_belt (ht : Admissible t 0) (x i j : Param)
    (hi : i = eU ∨ i = eV) (hj : j = eU ∨ j = eV) :
    covariant t 0 belt x i j = 0 := by
  have f (a : Param) (ha : a = eU ∨ a = eV) :
      d a belt x = Eu (belt x) ∨ d a belt x = Ev (belt x) :=
    ha.elim (fun h ↦ .inl (h.symm ▸ d_eU_belt x)) (fun h ↦ .inr (h.symm ▸ d_eV_belt x))
  rw [covariant, proj_d_d_belt, zero_add]
  exact equator_gamma ht _ (belt_unit x) (zs_belt x) (zt_belt x) _ _ (f i hi) (f j hj)

end Hopf.Ambient.Surface
