module

public import Submersion.Fiber.Modes

/-!
# Analysis and synthesis on a unit interval

The integral definition keeps the external real parameters
separate from the circle variable. Pointwise inversion and
coefficient extraction use the circle theorems of mathlib.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submersion.Fiber

open AddCircle (liftIoc liftIoc_zero_continuous liftIoc_zero_coe_apply)

def coeff (n : ℤ) (f : ℝ → ℂ) : ℂ :=
  ∫ t in Ioc (0:ℝ) 1, wave (-n) t * f t

def synth (c : ℤ → ℂ) (t : ℝ) : ℂ := ∑' n, wave n t * c n

theorem coeff_congr {f g : ℝ → ℂ} (e : EqOn f g (Ioc 0 1)) (n : ℤ) :
    coeff n f = coeff n g := by
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  exact congrArg (wave (-n) t * ·) (e ht)

theorem coeff_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    coeff n (fun t ↦ f t + g t) = coeff n f + coeff n g := by
  have h := (smooth_wave (-n)).continuous
  simp only [coeff, mul_add]
  exact integral_add ((h.mul hf).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((h.mul hg).integrableOn_Icc.mono_set Ioc_subset_Icc_self)

theorem coeff_scale (c : ℂ) (f : ℝ → ℂ) (n : ℤ) :
    coeff n (fun t ↦ c * f t) = c * coeff n f := by
  simp only [coeff, mul_left_comm (wave _ _) c, integral_const_mul]

theorem coeff_bound {C : ℝ} {f : ℝ → ℂ} (h : ∀ t ∈ Icc (0:ℝ) 1, ‖f t‖ ≤ C) (n : ℤ) :
    ‖coeff n f‖ ≤ C := by
  have b (t : ℝ) (ht : t ∈ Set.uIoc (0:ℝ) 1) : ‖wave (-n) t * f t‖ ≤ C := by
    rw [norm_mul, norm_wave, one_mul]
    rw [uIoc_of_le zero_le_one] at ht
    exact h _ (Ioc_subset_Icc_self ht)
  unfold coeff
  rw [← intervalIntegral.integral_of_le zero_le_one]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const b

theorem periodic_synth (c : ℤ → ℂ) (t : ℝ) : synth c (t+1) = synth c t := by
  simp only [synth, periodic]

theorem coeff_circle (f : AddCircle (1:ℝ) → ℂ) (n : ℤ) :
    coeff n (fun t ↦ f t) = AddCircle.fourierCoeff f n := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, zero_add,
    intervalIntegral.integral_of_le zero_le_one, div_one, one_smul]
  rfl

theorem coeff_eq (n : ℤ) (f : ℝ → ℂ) :
    coeff n f = AddCircle.fourierCoeffOn (by norm_num : (0:ℝ) < 1) f n := by
  have h := AddCircle.fourierCoeff_liftIoc_eq (T := 1) (a := 0) f n
  simp only [zero_add] at h
  refine Eq.trans ?_ h
  rw [← coeff_circle]
  exact coeff_congr (fun _ ht ↦ (liftIoc_zero_coe_apply ht).symm) n

theorem invert {f : ℝ → ℂ} (hf : Continuous f) (ends : f 0 = f 1)
    (s : Summable (fun n ↦ coeff n f)) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    synth (fun n ↦ coeff n f) t = f t := by
  let F : C(AddCircle (1:ℝ), ℂ) :=
    ⟨liftIoc 1 0 f, liftIoc_zero_continuous ends hf.continuousOn⟩
  have e (n) : coeff n f = AddCircle.fourierCoeff F n :=
    (coeff_congr (g := fun z ↦ F z)
      (fun _ hz ↦ (liftIoc_zero_coe_apply hz).symm) n).trans (coeff_circle F n)
  have r := AddCircle.hasSum_fourier_series_apply_of_summable (f := F)
    (s.congr e) (t : AddCircle (1:ℝ))
  have a : F t = f t := liftIoc_zero_coe_apply ht
  simp only [synth, e, wave, mul_comm _ (AddCircle.fourierCoeff _ _)]
  simpa only [smul_eq_mul, a] using r.tsum_eq

theorem analyze_synth {c : ℤ → ℂ} (h : Summable c) (n : ℤ) :
    coeff n (synth c) = c n := by
  let F (y : AddCircle (1:ℝ)) := ∑' k, AddCircle.fourier k y • c k
  have e : AddCircle.fourierCoeff F = c := AddCircle.fourierCoeff_tsum_fourier_smul h.norm
  exact (coeff_circle F n).trans (congrFun e n)

end Submersion.Fiber
