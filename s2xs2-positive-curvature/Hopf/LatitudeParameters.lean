import Hopf.LatitudeChange
import Hopf.NormalPolynomial

/-!
# Parameters of the normalized longitude shear
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface
open Normal (Motion Change point slope)

def parameters (x : Param) (v : Motion) (q : Param) : Change :=
  (normalize x (q.1 • v) q.2, q.2)

@[simp] theorem parameters_zero (x : Param) (v : Motion) : parameters x v 0 = 0 := by
  simp [parameters]

private theorem smooth_factor (x z : Param) :
    ContDiffAt ℝ ∞ (fun q : Param ↦ factor x (q.1 • z) q.2) 0 := by
  unfold factor weight drift
  fun_prop (disch := simp)

theorem smooth_parameters (x : Param) (v : Motion) : ContDiffAt ℝ ∞ (parameters x v) 0 := by
  unfold parameters normalize factor drift weight
  fun_prop (disch := simp)

theorem d_parameters (x : Param) (v : Motion) (a : Param) :
    d a (parameters x v) 0 =
      (a.1 • v - a.2 • slope (rotationField .first x), a.2) := by
  let row (b : Change) := (ContinuousLinearMap.id ℝ ℝ).smulRight b
  let u := row (v, 0)
  let w := row (-slope (rotationField .first x), 1)
  have hu : parameters x v ∘ (fun s : ℝ ↦ (s, (0 : ℝ))) = u := by
    funext s
    simp [parameters, u, row, Prod.smul_mk]
  have hw : parameters x v ∘ (fun r : ℝ ↦ ((0 : ℝ), r)) = w := by
    funext r
    simp [parameters, normalize, factor, weight, drift, w, row, Normal.slope]
  have hd := ((smooth_parameters x v).differentiableAt (by simp)).hasFDerivAt
  have du := hd.comp (f := fun s : ℝ ↦ (s, (0 : ℝ))) 0 (hasFDerivAt_prodMk_left 0 0)
  have dw := hd.comp (f := fun r : ℝ ↦ ((0 : ℝ), r)) 0 (hasFDerivAt_prodMk_right 0 0)
  rw [hu] at du
  rw [hw] at dw
  unfold d
  rw [← ContinuousLinearMap.comp_inl_add_comp_inr _ a, du.unique u.hasFDerivAt,
    dw.unique w.hasFDerivAt]
  simp [u, w, row, Prod.smul_mk, sub_eq_add_neg]

theorem regular_parameters (x : Param) (v : Motion) :
    ∀ᶠ q in 𝓝 (0 : Param), Nonpolar (point x (q.1 • v)) ∧ factor x (q.1 • v.1) q.2 ≠ 0 ∧
      Nonpolar (point x (parameters x v q).1) := by
  have c (z : ℝ) : ∀ᶠ q in 𝓝 (0 : Param), Real.cos (q.1 * z) ≠ 0 := by
    apply ContinuousAt.eventually_ne
    · fun_prop
    · simp
  filter_upwards [c v.1.1, c v.1.2,
    (smooth_factor x v.1).continuousAt.eventually_ne (y := 0) (by simp [factor, weight])]
      with q hu hv hf
  have hn : Nonpolar (point x (q.1 • v)) := by
    simpa [Nonpolar, point, Normal.hor, Normal.ver] using And.intro hu hv
  exact ⟨hn, hf, hn⟩

end Hopf.Ambient.Latitude
