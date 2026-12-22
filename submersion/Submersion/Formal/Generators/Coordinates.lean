module

public import Submersion.Formal.Image
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Division along a coordinate line in the plane

Integrate the first partial derivative along the line from the
coordinate hyperplane to the argument. This produces a global
smooth quotient whenever the restriction vanishes.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submersion.Formal.Generators

open MvPowerSeries

def z (i : Fin 2) : Base 2 := germ (𝓝 0) (coordinate i)

theorem taylor_z (i : Fin 2) : baseMap 2 (z i) = X i := by
  rw [z, baseMap_germ, coordinate_taylor]

def cut (i : Fin 2) (x : Coord 2) := x - x i • axis i

theorem cut_smooth (i : Fin 2) : ContDiff ℝ ∞ (cut i) :=
  contDiff_id.sub ((smooth (coordinate i)).smul contDiff_const)

theorem cut_self (i : Fin 2) (x : Coord 2) : cut i x i = 0 := by
  simp [cut, axis]

theorem cut_both (x : Coord 2) : cut 1 (cut 0 x) = 0 := by
  funext j
  fin_cases j <;> simp [cut, axis]

theorem cut_near (i : Fin 2) : Tendsto (cut i) (𝓝 0) (𝓝 0) := by
  simpa [cut] using (cut_smooth i).continuous.tendsto 0

def segment (i : Fin 2) (x : Coord 2) (t : ℝ) := cut i x + t • (x i • axis i)

def slope (i : Fin 2) (f : Smooth (Coord 2)) (x : Coord 2) (t : ℝ) :=
  (D (axis i) f).val (segment i x t)

theorem slope_smooth (i : Fin 2) (f : Smooth (Coord 2)) :
    ContDiff ℝ ∞ (fun p : Coord 2 × ℝ ↦ slope i f p.1 p.2) :=
  (smooth (D (axis i) f)).comp (((cut_smooth i).comp contDiff_fst).add
    (contDiff_snd.smul (((smooth (coordinate i)).comp contDiff_fst).smul contDiff_const)))

theorem line_deriv (i : Fin 2) (f : Smooth (Coord 2)) (x : Coord 2) (t : ℝ) :
    HasDerivAt (fun r ↦ f.val (segment i x r)) (x i * slope i f x t) t := by
  have a : HasDerivAt (segment i x) (x i • axis i) t := by
    simpa only [one_smul] using!
      ((hasDerivAt_id' t).smul_const (x i • axis i)).const_add (cut i x)
  have b := ((smooth f).differentiable (by simp) (segment i x t)).hasFDerivAt.comp_hasDerivAt t a
  rw [map_smul, smul_eq_mul] at b
  exact b

theorem line_integral (i : Fin 2) (f : Smooth (Coord 2)) (x : Coord 2) :
    f.val x - f.val (cut i x) = x i * ∫ t in Ioc (0:ℝ) 1, slope i f x t := by
  have p : Continuous (fun t : ℝ ↦ (x,t)) := continuous_const.prodMk continuous_id
  have c := (continuous_const (y := x i)).mul ((slope_smooth i f).continuous.comp p)
  rw [← integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ f.val (segment i x t)) (f' := fun t ↦ x i * slope i f x t)
      (fun t _ ↦ line_deriv i f x t) (c.intervalIntegrable _ _)]
  simp [segment, cut]

theorem divide (i : Fin 2) (f : Smooth (Coord 2)) :
    ∃ g : Smooth (Coord 2), ∀ x, f.val x - f.val (cut i x) = x i * g.val x := by
  have s : ContDiff ℝ ∞ (fun x ↦ ∫ t in Ioc (0:ℝ) 1, slope i f x t) :=
    ContDiff.parametric_integral (f := slope i f) isCompact_Icc Ioc_subset_Icc_self
      measure_Ioc_lt_top.ne (slope_smooth i f)
  exact ⟨⟨_, s⟩, line_integral i f⟩

theorem factors {f : Smooth (Coord 2)} (h : f.val 0 = 0) :
    ∃ g k : Smooth (Coord 2), f = coordinate 0 * g + coordinate 1 * k := by
  obtain ⟨g, hg⟩ := divide 0 f
  obtain ⟨l, hl⟩ := divide 1 f
  let k : Smooth (Coord 2) := ⟨l.val ∘ cut 0, (smooth l).comp (cut_smooth 0)⟩
  refine ⟨g, k, Subtype.ext (funext fun x ↦ ?_)⟩
  have e := hl (cut 0 x)
  rw [cut_both, h, sub_zero, show cut 0 x 1 = x 1 by simp [cut, axis]] at e
  change f.val x = x 0 * g.val x + x 1 * l.val (cut 0 x)
  rw [← hg, ← e, sub_add_cancel]

theorem pair {r : Base 2} (h : constantCoeff (baseMap 2 r) = 0) :
    ∃ g k : Base 2, r = z 0 * g + z 1 * k := by
  obtain ⟨f, rfl⟩ := germ_surjective _ r
  rw [baseMap_germ] at h
  obtain ⟨g, k, e⟩ := factors ((expand_constant axis 0 f).symm.trans h)
  exact ⟨germ _ g, germ _ k, by rw [e, map_add, map_mul, map_mul]; rfl⟩

end Submersion.Formal.Generators
