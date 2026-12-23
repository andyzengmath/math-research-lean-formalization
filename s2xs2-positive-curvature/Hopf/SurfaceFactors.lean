import Hopf.SurfaceEquality
import Hopf.SurfaceFlux

/-!
# Time factors in the rotation criterion

The local factor of order `n` kills every time derivative of order less than `n`.
Affine latitude fields realize arbitrary height data at each longitude pair.
-/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Surface

open Cheeger Deformation

/-- Divisibility by a power of time with a smooth quotient at zero. -/
def HasTimeFactor (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), f t = t ^ k * g t

theorem HasTimeFactor.jetZero {k : ℕ} {f : ℝ → ℝ} (h : HasTimeFactor k f) :
    jetZero k f := by
  obtain ⟨g, hg, he⟩ := h
  intro n hn
  have hp : ContDiffAt ℝ n (fun t : ℝ ↦ t ^ k) 0 := by fun_prop
  change f =ᶠ[𝓝 0] (fun t ↦ t ^ k) * g at he
  rw [he.iteratedDeriv_eq n, iteratedDeriv_mul hp (hg.of_le (by simp))]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hne : i ≠ k := by omega
  rw [iteratedDeriv_fun_pow_zero]
  simp [hne]

private theorem jetZero_congr_factor {k : ℕ} {f g : ℝ → ℝ}
    (he : f =ᶠ[𝓝 0] g) (h : HasTimeFactor k g) : jetZero k f := by
  intro n hn
  rw [he.iteratedDeriv_eq n]
  exact h.jetZero n hn

private theorem affine_liftData (x : Param) (v : E) :
    ∃ w : Param → Param, ContDiff ℝ ∞ w ∧ liftData w x = v := by
  let c : Param := (v.1.1, v.2.1)
  let a : Param := (v.1.2.1, v.2.2.1)
  let b : Param := (v.1.2.2, v.2.2.2)
  let w := fun y : Param ↦ c + (y.1 - x.1) • a + (y.2 - x.2) • b
  refine ⟨w, by dsimp only [w]; fun_prop, ?_⟩
  have hu := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).sub_const x.1).smul_const a
  have hv := ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).sub_const x.2).smul_const b
  have hd := ((hasFDerivAt_const (𝕜 := ℝ) c x).add hu).add hv
  have dw (i : Param) : d i w x = i.1 • a + i.2 • b := by
    exact (DFunLike.congr_fun hd.fderiv i).trans (by simp)
  simp only [liftData, dw]
  simp [eU, eV, w, a, b, c]

/-- The negative sign comes from varying the common normal to the two rotating circles. -/
theorem rotation_liftData (k : AngleRotation) (x : Param) :
    liftData (rotationField k) x =
      -(match k with
        | .first => tiltA (belt x)
        | .second => tiltB (belt x)) := by
  have hd := (((k.hasDerivAt_value x.1).hasFDerivAt.comp x
    (hasFDerivAt_fst (𝕜 := ℝ) (p := x))).prodMk
    ((k.hasDerivAt_value x.2).hasFDerivAt.comp x (hasFDerivAt_snd (𝕜 := ℝ) (p := x))))
  have dw (i : Param) : d i (rotationField k) x = (i.1 * k.slope x.1, i.2 * k.slope x.2) := by
    exact (DFunLike.congr_fun hd.fderiv i).trans (by simp)
  cases k <;> simp [liftData, dw, rotationField, AngleRotation.value, AngleRotation.slope,
    tiltA, tiltB, belt, eU, eV]

/-- The three surface time factors imply all twenty derivative conditions at every frame. -/
theorem rotationJets_of_factors
    (hl : ∀ (x : Param) (w : Param → Param), ContDiff ℝ ∞ w →
      HasTimeFactor 2 (fun t ↦ variation t (moving x w) x eU eV))
    (hr : ∀ (x : Param) (k : AngleRotation),
      HasTimeFactor 4 (fun t ↦ variation t (moving x (rotationField k)) x eU eV))
    (hq : ∀ (x : Param), HasTimeFactor 4 (fun t ↦
      variation t (moving x (rotationField .first)) x eV eV / 2 - 16 * t ^ 3)) :
    RotationJets := by
  intro p hp hs ht
  obtain ⟨x, rfl⟩ := exists_belt hp hs ht
  change DirectionalJets (angularFrame x)
  have mixed (w : Param → Param) (hw : ContDiff ℝ ∞ w) :
      verticalSlope (angularFrame x) (liftData w x) =ᶠ[𝓝 0]
        fun t ↦ variation t (moving x w) x eU eV :=
    variation_coefficients.mono fun _ h ↦ (h x hw).1
  have low (v : E) : jetZero 2 (verticalSlope (angularFrame x) v) := by
    obtain ⟨w, hw, rfl⟩ := affine_liftData x v
    exact jetZero_congr_factor (mixed w hw) (hl x w hw)
  have sm (k : AngleRotation) : ContDiff ℝ ∞ (rotationField k) :=
    contDiff_iff_contDiffAt.mpr (smooth_rotationField k)
  have high (k : AngleRotation) :
      jetZero 4 (verticalSlope (angularFrame x) (liftData (rotationField k) x)) :=
    jetZero_congr_factor (mixed _ (sm k)) (hr x k)
  have hn : columns (angularFrame x) ∈ normalFrames := angular_normal _ _ _ _
  have flip (v : E) (h : jetZero 4 (verticalSlope (angularFrame x) (-v))) :
      jetZero 4 (verticalSlope (angularFrame x) v) := by
    intro n hn'
    have hz : slopeJet hn n (-v) = 0 := h n hn'
    change slopeJet hn n v = 0
    simpa using hz
  refine ⟨flip _ ?_, flip _ ?_, low _, low _, low _, low _, ?_⟩
  · change jetZero 4 (verticalSlope (angularFrame x) (-tiltA (belt x)))
    simpa only [rotation_liftData] using high .first
  · change jetZero 4 (verticalSlope (angularFrame x) (-tiltB (belt x)))
    simpa only [rotation_liftData] using high .second
  · apply jetZero_congr_factor _ (hq x)
    filter_upwards [variation_coefficients] with t h
    exact congrArg (· - 16 * t ^ 3) (h x (sm .first)).2

end Hopf.Ambient.Surface
