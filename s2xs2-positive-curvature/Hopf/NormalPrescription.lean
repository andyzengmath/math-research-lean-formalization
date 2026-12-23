import Hopf.NormalEntries

/-!
# Prescribing the lowered variation on the equator

The angular bilinear form is linear in latitude, with a latitude cutoff.
Its normal derivative at latitude zero recovers the three prescribed covectors.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

private def du : Dual :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Param Param)

private def dv : Dual :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Param Param)

/-- The three angular coefficients give a metric variation linear in latitude. -/
private def angularForm (C : Columns) : Param →L[ℝ] Metric :=
  C.1.smulRight (du.smulRight du) +
    C.2.1.smulRight (du.smulRight dv + dv.smulRight du) +
    C.2.2.smulRight (dv.smulRight dv)

private theorem angularForm_apply (C : Columns) (z : Param) (a b : Space) :
    angularForm C z a b =
      C.1 z * (a.1.1 * b.1.1) + C.2.1 z * (a.1.1 * b.1.2 + a.1.2 * b.1.1) +
        C.2.2 z * (a.1.2 * b.1.2) := rfl

/-- A symmetric perturbation with only angular entries. -/
def prescribe (W : Param → Columns) (χ : Param → ℝ) (p : Space) : Metric :=
  ((-2 * χ p.2) • angularForm (W p.1)) p.2

theorem prescribe_apply (W : Param → Columns) (χ : Param → ℝ) (p a b : Space) :
    prescribe W χ p a b = -2 * χ p.2 *
      ((W p.1).1 p.2 * (a.1.1 * b.1.1) +
        (W p.1).2.1 p.2 * (a.1.1 * b.1.2 + a.1.2 * b.1.1) +
        (W p.1).2.2 p.2 * (a.1.2 * b.1.2)) := rfl

theorem prescribe_vertical (W : Param → Columns) (χ : Param → ℝ) (p a : Space) (v : Param) :
    prescribe W χ p (ver v) a = 0 ∧ prescribe W χ p a (ver v) = 0 := by
  simp [prescribe_apply, ver]

theorem prescribe_sym (W : Param → Columns) (χ : Param → ℝ) (p : Space) :
    sym (prescribe W χ p) := by
  intro a b
  rw [prescribe_apply, prescribe_apply]
  ring

theorem prescribe_zero_of_cutoff (W : Param → Columns) (χ : Param → ℝ)
    {p : Space} (hχ : χ p.2 = 0) : prescribe W χ p = 0 := by
  simp [prescribe, hχ]

theorem prescribe_on_equator (W : Param → Columns) (χ : Param → ℝ) (x : Param) :
    prescribe W χ (hor x) = 0 := by
  change ((-2 * χ 0) • angularForm (W x)) 0 = 0
  exact map_zero _

theorem prescribe_entries (W : Param → Columns) (χ : Param → ℝ) (y z : Param) :
    prescribe W χ (y, z) (hor eU) (hor eU) = -2 * χ z * (W y).1 z ∧
    prescribe W χ (y, z) (hor eU) (hor eV) = -2 * χ z * (W y).2.1 z ∧
    prescribe W χ (y, z) (hor eV) (hor eV) = -2 * χ z * (W y).2.2 z := by
  simp [prescribe_apply, hor, eU, eV]

variable {W : Param → Columns} {χ : Param → ℝ} {x : Param}

private theorem smooth_coefficient {p : Space}
    (hW : ContDiffAt ℝ ∞ W p.1) (hχ : ContDiffAt ℝ ∞ χ p.2) :
    ContDiffAt ℝ ∞ (fun q : Space ↦ (-2 * χ q.2) • angularForm (W q.1)) p := by
  have hw : ContDiffAt ℝ ∞ (fun q : Space ↦ W q.1) p := hW.comp _ contDiffAt_fst
  exact (contDiffAt_const.mul (hχ.comp _ contDiffAt_snd)).smul
    (((hw.fst.smulRight contDiffAt_const).add
      (hw.snd.fst.smulRight contDiffAt_const)).add (hw.snd.snd.smulRight contDiffAt_const))

theorem smoothAt_prescribe {p : Space}
    (hW : ContDiffAt ℝ ∞ W p.1) (hχ : ContDiffAt ℝ ∞ χ p.2) :
    ContDiffAt ℝ ∞ (prescribe W χ) p :=
  (smooth_coefficient hW hχ).clm_apply contDiffAt_snd

theorem smooth_prescribe (hW : ContDiff ℝ ∞ W) (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (prescribe W χ) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ smoothAt_prescribe hW.contDiffAt hχ.contDiffAt

theorem tangentZero_prescribe (hW : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ W y)
    (hχ : ∀ᶠ z in 𝓝 (0 : Param), ContDiffAt ℝ ∞ χ z) :
    TangentZero (prescribe W χ) x where
  smooth := by
    filter_upwards [(continuous_fst.tendsto (hor x)).eventually hW,
      (continuous_snd.tendsto (hor x)).eventually hχ] with p hw hc
    exact smoothAt_prescribe hw hc
  symmetric := Eventually.of_forall (prescribe_sym W χ)
  vanish := Eventually.of_forall fun y i j ↦ by
    simp [restriction, prescribe_on_equator]

private theorem prescribe_fderiv (hW : ContDiffAt ℝ ∞ W x) (hχ : ContDiffAt ℝ ∞ χ 0)
    (v : Space) : fderiv ℝ (prescribe W χ) (hor x) v =
      (-2 * χ 0) • angularForm (W x) v.2 := by
  have hd := ((smooth_coefficient (p := hor x) hW hχ).differentiableAt (by simp)).hasFDerivAt
  have h := hd.clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (p := hor x))
  exact (DFunLike.congr_fun h.fderiv v).trans (by simp [hor])

theorem D_prescribe (hW : ContDiffAt ℝ ∞ W x) (hχ : ContDiffAt ℝ ∞ χ 0)
    (hOne : χ 0 = 1) : D (prescribe W χ) x = W x := by
  have hs (i j z : Param) :
      shape (prescribe W χ) x i j z = angularForm (W x) z (hor i) (hor j) := by
    change lowered (hor i) (hor j) _ (ver z) = _
    rw [lowered_apply, prescribe_fderiv hW hχ, prescribe_fderiv hW hχ, prescribe_fderiv hW hχ]
    simp [hor, ver, hOne, smul_apply, smul_eq_mul]
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro z
    change shape (prescribe W χ) x eU eU z = _
    simp [hs, angularForm_apply, hor, eU]
  · apply Prod.ext
    · apply ContinuousLinearMap.ext
      intro z
      change shape (prescribe W χ) x eU eV z = _
      simp [hs, angularForm_apply, hor, eU, eV]
    · apply ContinuousLinearMap.ext
      intro z
      change shape (prescribe W χ) x eV eV z = _
      simp [hs, angularForm_apply, hor, eV]

theorem periodic_prescribe {p : Param} (h : Function.Periodic W p) :
    Function.Periodic (prescribe W χ) (hor p) := by
  intro q
  simp [prescribe, hor, h q.1]

end Hopf.Ambient.Normal
