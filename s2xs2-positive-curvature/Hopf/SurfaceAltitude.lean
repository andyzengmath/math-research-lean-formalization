import Hopf.SurfacePerturb
import Hopf.Reflection

/-!
# Height dependence of the two terms in the acceleration
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Surface

attribute [local irreducible] gForm perturb baseForm initial L

private theorem mirror_generator (p : E) : mirror (L p) = -L (mirror p) := by
  have formula (n : E) : mirror n =
      ((n.1.1, n.1.2.1, -n.1.2.2), (n.2.1, n.2.2.1, -n.2.2.2)) := rfl
  rw [formula (L p), formula p]
  ext <;> simp [L, orbit, cross, eB]

private theorem horizontal_lower (t : ℝ) {p u n : E} (hp : unitSphereProduct p)
    (h : mirror p = p) (hu : mirror u = u) (hn : mirror n = n) :
    lowerL t p u n = 0 := by
  have m : baseForm t p (mirror (L u)) (mirror n) = baseForm t p (L u) n := by
    simp only [base_apply]
    simpa only [h] using initial_mirror t p (L u) n
  have e (a b c : E) : fderiv ℝ (baseForm t) p (mirror a) (mirror b) (mirror c) =
      fderiv ℝ (baseForm t) p a b c := by
    rw [base_deriv t hp, base_deriv t hp]
    simpa only [h] using dInitial_mirror t p hp a b c
  have d₁ := e u (L p) n
  have d₂ := e (L p) u n
  have d₃ := e n u (L p)
  simp only [mirror_generator, hu, h, hn, map_neg, neg_apply] at m d₁ d₂ d₃
  rw [lowerL_form t hp, lower_apply]
  linarith only [m,d₁,d₂,d₃]

def altitude (n : E) : Param := (zs n, zt n)

private theorem horizontal_altitude (n : E) : mirror (n - vert (altitude n)) =
    n - vert (altitude n) := by
  apply (mirror_fixed_iff _).mpr
  simp [zs, zt, vert, altitude, eC, dot]

theorem lowerL_altitude (t : ℝ) (x i : Param) (n : E) :
    lowerL t (belt x) (d i belt x) n =
      lowerL t (belt x) (d i belt x) (vert (altitude n)) := by
  have h (y : Param) := (mirror_fixed_iff _).mpr (And.intro (zs_belt y) (zt_belt y))
  have hv : mirror (d i belt x) = d i belt x := by
    have hs := (smooth_belt_at x).differentiableAt (by simp)
    have e := DFunLike.congr_fun (mirror.hasFDerivAt.comp x hs.hasFDerivAt).fderiv i
    rw [show mirror ∘ belt = belt from funext h] at e
    exact e.symm
  have e := horizontal_lower t (belt_unit x) (h x) hv (horizontal_altitude n)
  simp only [lowerL_form t (belt_unit x), map_sub] at e ⊢
  linarith only [e]

theorem perturb_altitude (t : ℝ) (x : Param) (n u v : E) :
    fderiv ℝ (perturb t) (belt x) n u v =
      fderiv ℝ (perturb t) (belt x) (vert (altitude n)) u v := by
  have h := (mirror_fixed_iff _).mp (horizontal_altitude n)
  have ha : ContDiffAt ℝ ∞ (perturb t) (belt x) :=
    smooth_perturb contDiffAt_const contDiffAt_id (belt_unit x)
  have he : fderiv ℝ (perturb t) (belt x) (n - vert (altitude n)) u v = 0 := by
    rw [← form_derivative (ha.differentiableAt (by simp))]
    simp only [perturb_apply]
    exact pTensor_equator_tangent t (belt_unit x) (zs_belt x) (zt_belt x) h.1 h.2 u v
  simpa only [map_sub, sub_apply, sub_eq_zero] using he

theorem perturb_symm (t : ℝ) (x : Param) (n u v : E) :
    fderiv ℝ (perturb t) (belt x) n u v = fderiv ℝ (perturb t) (belt x) n v u := by
  have h : ContDiffAt ℝ ∞ (perturb t) (belt x) :=
    smooth_perturb contDiffAt_const contDiffAt_id (belt_unit x)
  apply derivative_symm (h.differentiableAt (by simp)) _ n u v
  intro p a b
  simp only [perturb, smul_apply, sub_apply, gForm_apply, g_symm _ _ _ a b]

end Hopf.Ambient.Surface
