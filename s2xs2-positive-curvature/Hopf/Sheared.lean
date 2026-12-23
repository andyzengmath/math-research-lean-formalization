import Hopf.Comparison
import Hopf.Section
import Hopf.UniformTaylor

/-!
# Uniform remainder for the sheared curvature

Take the actual first and second Taylor coefficients in r. It suffices to
establish regularity on the compact slice of orthonormal frames because
the linear shear commutes with every change of columns.
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient

attribute [local irreducible] sectionValue gForm

def sheared (t r : ℝ) (z : E × E × E) : ℝ :=
  18 * sectionValue t r z.1 (shear z.1 r z.2.1) (shear z.1 r z.2.2)

def curve (t : ℝ) (x : Frame ℝ) (r : ℝ) : ℝ := sheared t r (x.p, x.u, x.v)

def firstCoeff (t : ℝ) (x : Frame ℝ) : ℝ := deriv (curve t x) 0

def secondCoeff (t : ℝ) (x : Frame ℝ) : ℝ := deriv (deriv (curve t x)) 0 / 2

theorem shear_zero_param (p u : E) : shear p (0 : ℝ) u = u := by
  change u - (0 * lam p u) • L p = u
  rw [zero_mul, zero_smul, sub_zero]

theorem curve_zero (t : ℝ) (x : Frame ℝ) : curve t x 0 = 18 * sec t 0 x := by
  simp only [curve, sheared, shear_zero_param, sec]

theorem curve_eq (t : ℝ) (x : Frame ℝ) {r : ℝ} (hr : |r| < 1) :
    curve t x r = 18 * sec t r (phi r x) := by
  obtain ⟨lo, hi⟩ := abs_lt.mp hr
  obtain ⟨hp, hu, hv⟩ := phi_spec r lo hi x
  simp only [curve, sheared, sec, hp, hu, hv]

theorem curve_normalize (t : ℝ) (x : Frame ℝ) (a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    curve t x = fun r ↦ sheared t r (x.p, a • x.u, b • x.u + c • x.v) := by
  funext r
  have h (s q : ℝ) :
      shear x.p r (s • x.u + q • x.v) = s • shear x.p r x.u + q • shear x.p r x.v :=
    shear_combination x.p r s q x.u x.v
  have h₁ : shear x.p r (a • x.u) = a • shear x.p r x.u := by
    simpa only [zero_smul, add_zero] using h a 0
  have basis := sectionValue_basis t r x.hp (shear x.p r x.u) (shear x.p r x.v)
    a 0 b c (by simpa using mul_ne_zero ha hc)
  simp only [zero_smul, add_zero] at basis
  simp only [curve, sheared, h₁, h, basis]

theorem smooth_shear {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {p u : X → E} {r : X → ℝ}
    (hp : ContDiffAt ℝ ∞ p x) (hr : ContDiffAt ℝ ∞ r x) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun z ↦ shear (p z) (r z) (u z)) x := by
  change ContDiffAt ℝ ∞ (fun z ↦ u z - (r z * lam (p z) (u z)) • L (p z)) x
  unfold lam L
  fun_prop

theorem admissible_zero : Admissible 0 0 := by
  obtain ⟨δ, hd, h⟩ := admissible_box
  exact h 0 0 (by rwa [abs_zero]) (by rwa [abs_zero])

theorem smooth_sheared_at {t : ℝ} (ha : Admissible t 0) (z : E × E × E) (hz : z ∈ normalFrames) :
    ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × E × E × E ↦ sheared y.1.1 y.1.2 y.2) ((t, 0), z) := by
  have hu := normal_frame z hz
  have hi : Independent (shear z.1 0 z.2.1) (shear z.1 0 z.2.2) := by
    rwa [shear_zero_param, shear_zero_param]
  exact contDiffAt_const.mul
    (smooth_sectionValue contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd.fst
      (smooth_shear contDiffAt_snd.fst contDiffAt_fst.snd contDiffAt_snd.snd.fst)
      (smooth_shear contDiffAt_snd.fst contDiffAt_fst.snd contDiffAt_snd.snd.snd)
      ha hz.1 hi)

theorem smooth_sheared (z : E × E × E) (hz : z ∈ normalFrames) :
    ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × E × E × E ↦ sheared y.1.1 y.1.2 y.2) ((0, 0), z) :=
  smooth_sheared_at admissible_zero z hz

/-- The uniform Taylor estimate (6.4) in the normalization 18 sec, for every frame. -/
theorem curvature_taylor :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ ∀ t r : ℝ, |t| < δ → |r| < δ → ∀ x : Frame ℝ,
      |curve t x r - 18 * sec t 0 x| ≤ M * |r| ∧
      |curve t x r - (18 * sec t 0 x + r * firstCoeff t x + r^2 * secondCoeff t x)| ≤
        M * |r|^3 := by
  obtain ⟨M, δ, hM, hd, bound⟩ :=
    uniform_taylor normalFrames compact_normalFrames sheared smooth_sheared
  refine ⟨M, δ, hM, hd, ?_⟩
  intro t r ht hr x
  obtain ⟨a, b, c, ha, hc, norm⟩ := normalize_frame x
  unfold firstCoeff secondCoeff
  rw [← curve_zero, curve_normalize t x a b c ha hc]
  exact bound _ norm t r ht hr

end Hopf.Ambient
