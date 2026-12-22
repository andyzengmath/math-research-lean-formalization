module

public import Submersion.Interval.Slices
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.ProjIcc

/-!
# A Hilbert code for the values of a function on a compact interval

The data are a value at the left endpoint and the L² class of the derivative.
Inner products with interval indicators recover all intermediate values.
The evaluation norms are bounded independently of the intermediate point.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Submersion.Interval

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {I : Set ℝ} {Y : Set P}

def dx (u : ℝ × P → ℝ) (z : ℝ × P) : ℝ := fderiv ℝ u z (1,0)

theorem smooth_dx (op : IsOpen I) (yo : IsOpen Y)
    {u : ℝ × P → ℝ} (s : ContDiffOn ℝ ∞ u (I ×ˢ Y)) :
    ContDiffOn ℝ ∞ (dx u) (I ×ˢ Y) :=
  (s.fderiv_of_isOpen (op.prod yo) (by simp)).clm_apply contDiffOn_const

theorem dx_at (op : IsOpen I) (yo : IsOpen Y) {u : ℝ × P → ℝ}
    (s : ContDiffOn ℝ ∞ u (I ×ˢ Y)) {x : ℝ} (hx : x ∈ I) {y : P} (hy : y ∈ Y) :
    HasDerivAt (fun t ↦ u (t,y)) (dx u (x,y)) x := by
  have df := (s.contDiffAt ((op.prod yo).mem_nhds
    (show (x,y) ∈ I ×ˢ Y from ⟨hx,hy⟩))).differentiableAt (by simp)
  exact (df.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)).hasDerivAt

namespace Sobolev

abbrev μ (a b : ℝ) : Measure ℝ := volume.restrict (Ioc a b)

abbrev Block (a b : ℝ) := WithLp 2 (ℝ × Lp ℝ 2 (μ a b))

variable {a b : ℝ}

def clamp (h : a ≤ b) : C(ℝ, Icc a b) := ⟨projIcc a b h, continuous_projIcc⟩

/-- A bounded continuous extension represents the L² class on the interval. -/
def extend (h : a ≤ b) : C(Icc a b, ℝ) →L[ℝ] BoundedContinuousFunction ℝ ℝ :=
  let e := ContinuousMap.linearIsometryBoundedOfCompact (Icc a b) ℝ ℝ
  (BoundedContinuousFunction.compContinuousCLM ℝ ℝ (clamp h)).comp
    e.toContinuousLinearEquiv.toContinuousLinearMap

theorem extend_eq (h : a ≤ b) (f : C(Icc a b, ℝ)) {t : ℝ} (ht : t ∈ Icc a b) :
    extend h f t = f ⟨t,ht⟩ := by
  change f (projIcc a b h t) = _
  rw [projIcc_of_mem h ht]

def includeL2 (h : a ≤ b) : C(Icc a b, ℝ) →L[ℝ] Lp ℝ 2 (μ a b) :=
  (BoundedContinuousFunction.toLp 2 (μ a b) ℝ).comp (extend h)

def window (a b x : ℝ) : Lp ℝ 2 (μ a b) :=
  indicatorConstLp 2 (s := Ioc a x) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)

def evaluate (a b x : ℝ) : Block a b →L[ℝ] ℝ :=
  WithLp.fstL 2 ℝ ℝ _ + (innerSL ℝ (window a b x)).comp (WithLp.sndL 2 ℝ ℝ _)

theorem evaluate_eq (a b x : ℝ) (u : Block a b) :
    evaluate a b x u = u.fst + ⟪window a b x, u.snd⟫_ℝ := rfl

theorem uniform_bound (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖evaluate a b x‖ ≤ C := by
  let R := (μ a b).real univ ^ (1 / (2 : ENNReal).toReal)
  have p : 0 ≤ R := Real.rpow_nonneg measureReal_nonneg _
  have le (x : ℝ) : ‖window a b x‖ ≤ R := by
    unfold window
    refine norm_indicatorConstLp_le.trans ?_
    rw [norm_one, one_mul]
    exact Real.rpow_le_rpow measureReal_nonneg (measureReal_mono (subset_univ _)) (by positivity)
  refine ⟨1 + R, by positivity, fun x ↦ (evaluate a b x).opNorm_le_bound (by positivity) ?_⟩
  intro u
  rw [evaluate_eq, add_mul, one_mul]
  refine (norm_add_le _ _).trans (add_le_add (WithLp.norm_fst_le ℝ u) ?_)
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul (le x) (WithLp.norm_snd_le ℝ u) (norm_nonneg _) p)

theorem integrate (h : a ≤ b) (f : C(Icc a b, ℝ)) {x : ℝ} (hx : x ∈ Icc a b)
    {g : ℝ → ℝ} (hg : ∀ t : Icc a b, f t = g t) :
    ⟪window a b x, includeL2 h f⟫_ℝ = ∫ t in a..x, g t := by
  rw [window, L2.inner_indicatorConstLp_eq_setIntegral_inner, intervalIntegral.integral_of_le hx.1]
  have sub : Ioc a x ⊆ Ioc a b := Ioc_subset_Ioc_right hx.2
  have e : (μ a b).restrict (Ioc a x) = volume.restrict (Ioc a x) :=
    Measure.restrict_restrict_of_subset sub
  have ae : (⇑(includeL2 h f)) =ᵐ[μ a b] (extend h f) :=
    BoundedContinuousFunction.coeFn_toLp 2 (μ a b) ℝ (extend h f)
  rw [← e]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae ae, ae_restrict_mem measurableSet_Ioc] with t ht hm
  have mem : t ∈ Icc a b := ⟨hm.1.le, hm.2.trans hx.2⟩
  simp only [Real.inner_apply, one_mul, ht, extend_eq h f mem, hg]

/-- One smooth block provides all point evaluations on this compact interval. -/
theorem block (op : IsOpen I) (yo : IsOpen Y) {u : ℝ × P → ℝ}
    (s : ContDiffOn ℝ ∞ u (I ×ˢ Y)) (h : a ≤ b) (sub : Icc a b ⊆ I) :
    ∃ G : P → Block a b, ContDiffOn ℝ ∞ G Y ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Y, evaluate a b x (G y) = u (x,y) := by
  have sd := smooth_dx op yo s
  obtain ⟨D, sm, val⟩ := smooth_slices op yo sd
    (p := fun z : Icc a b ↦ z.val) continuous_subtypeVal (fun z ↦ sub z.2)
  have sa : ContDiffOn ℝ ∞ (fun y ↦ u (a,y)) Y :=
    s.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy ↦ ⟨sub ⟨le_rfl, h⟩, hy⟩)
  let G (y) := WithLp.toLp 2 (u (a,y), includeL2 h (D y))
  refine ⟨G, ?_, ?_⟩
  · exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Lp ℝ 2 (μ a b))).symm.contDiff.comp_contDiffOn
      (sa.prodMk ((includeL2 h).contDiff.comp_contDiffOn sm))
  intro x hx y hy
  have mem (t) (ht : t ∈ uIcc a x) : t ∈ I := by
    rw [uIcc_of_le hx.1] at ht
    exact sub (Icc_subset_Icc_right hx.2 ht)
  have cg : ContinuousOn (fun t ↦ dx u (t,y)) (uIcc a x) :=
    sd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨mem t ht, hy⟩
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ dx_at op yo s (mem t ht) hy) cg.intervalIntegrable
  change u (a,y) + ⟪window a b x, includeL2 h (D y)⟫_ℝ = _
  rw [integrate h (D y) hx (g := fun t ↦ dx u (t,y)) (val y hy), ftc, add_sub_cancel]

end Sobolev

end Submersion.Interval
