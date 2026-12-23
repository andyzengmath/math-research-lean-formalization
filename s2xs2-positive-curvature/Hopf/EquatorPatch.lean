import Hopf.FrameDisplacement
import Hopf.Parity
import Hopf.LiftSplitting

/-!
# Inverse coordinates on the product of equators

Restrict the centered chart to the two angular columns and recover the
two coefficients by scalar products. This works also over the diagonal
and antidiagonal of the product.
-/

noncomputable section
open Filter
open scoped Topology ContDiff
namespace Hopf.Ambient.Deformation
open Cheeger

private def angularPair (p w : E) : ℝ × ℝ :=
  (dot (cross eC p.1) w.1, dot (cross eC p.2) w.2)

private theorem pair_eval {p : E} (hp : unitSphereProduct p) (he : aligned eC p)
    (a b : ℝ) : angularPair p (a • Eu p + b • Ev p) = (a,b) := by
  have hc : dot (eC : Vec) eC = 1 := by norm_num [dot, eC]
  have scale (x y : Vec) (s : ℝ) : dot x (s • y) = s * dot x y := dot_scale_right s x y
  have len (x : Vec) : dot (cross eC x) (cross eC x) =
      dot eC eC * dot x x - (dot eC x)^2 := lagrange eC x
  simp only [angularPair, Eu, Ev, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    show (zero3 : Vec) = 0 by rfl, smul_zero, zero_add, add_zero, scale, len, hc, hp.1, hp.2,
    he.1, he.2]
  norm_num

private theorem inv_aligned {p y : E} (he : aligned eC p) (hy : aligned eC y) :
    aligned eC (chartInv p y) := by
  simp [aligned, eC, dot] at he hy
  simp [aligned, eC, dot, chartInv, chartInv3, he.1, he.2, hy.1, hy.2]

/-- The restriction has a continuous two-sided inverse near every equatorial point. -/
theorem equator_patch {p : E} (hp : unitSphereProduct p) (he : aligned eC p) :
    ∃ f : E → ℝ × ℝ, ContinuousAt f p ∧ f p = 0 ∧
      (∀ a b : ℝ, f (chart p (a • Eu p + b • Ev p)) = (a,b)) ∧
      ∀ᶠ y in 𝓝 p, unitSphereProduct y → aligned eC y →
        chart p ((f y).1 • Eu p + (f y).2 • Ev p) = y := by
  let f := fun y ↦ angularPair p (chartInv p y)
  have read (a b : ℝ) : f (chart p (a • Eu p + b • Ev p)) = (a,b) := by
    have ht : tangentAt p (a • Eu p + b • Ev p) := by
      let z := equatorFrame p hp he.1 he.2
      change tangentAt z.p (add6 (scale6 a z.u) (scale6 b z.v))
      simp [tangentAt, add6, scale6, dot_add_right, dot_scale_right, z.hu.1, z.hu.2,
        z.hv.1, z.hv.2]
    unfold f
    rw [chartInv_chart p _ hp ht, pair_eval hp he]
  refine ⟨f, ?_, by simpa using! read 0 0, read, ?_⟩
  · have h : Continuous (angularPair p) := by unfold angularPair dot; fun_prop
    exact h.continuousAt.comp (smooth_chartInv (p := fun _ ↦ p) (y := fun y ↦ y)
      contDiffAt_const contDiffAt_id (center_patch hp)).continuousAt
  · have patch : ∀ᶠ y in 𝓝 p, chartPatch p y :=
      (isOpen_chartPatch p).mem_nhds (center_patch hp)
    filter_upwards [patch] with y h
    intro hy ey
    obtain ⟨a,b,e⟩ := fixed_angular p hp he.1 he.2 _ (chartInv_tangent p y hp)
      ((mirror_fixed_iff _).mpr (inv_aligned he ey))
    have k : f y = (a,b) := by unfold f; rw [e, pair_eval hp he]
    rw [k]
    exact (congrArg (chart p) e.symm).trans (chart_chartInv p y hp hy h)

end Hopf.Ambient.Deformation
