import Hopf.TorusChart
import Hopf.MixedPotential
import Hopf.Hessian
import Hopf.ChartRegularity

/-!
# The Hessian contribution on a torus plane

Only the mixed derivative of the quartic potential contributes. The cubic
change in the second angular entry is constant along the other parameter axis.
-/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Deformation

attribute [local irreducible] chartMetric mix

def angularTerm (p : E) (m : V3 ℝ) : ℝ :=
  (dot eA m)^2 * intrinsic (dot p.1 p.2) + (dot eB m)^2 * intrinsic (-dot p.1 p.2)

private theorem perpendicular_entry (H : E → Form) (hH : ContDiff ℝ ∞ H) (u v : E)
    {a : ℝ} (h : ∀ s : ℝ, H (s • u) v v = a) :
    fderiv ℝ (fderiv ℝ H) 0 u u v v = 0 := by
  rw [← axis_entry H hH, funext h]
  rw [show 2 = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const]

theorem torus_hessian (t : ℝ) {p : E} {m : V3 ℝ} (hp : unitSphereProduct p)
    (hm : dot m m = 1) (hx : dot m p.1 = 0) (hy : dot m p.2 = 0) :
    let D := fderiv ℝ (fderiv ℝ (chartMetric t 0 p)) 0
    let u := torusU p m
    let v := torusV p m
    D u v v u = t^4 * angularTerm p m ∧ D v u u v = t^4 * angularTerm p m ∧
      D u u v v = 0 ∧ D v v u u = 0 := by
  have h := chartMetric_smooth t 0 hp
  have k := torus_chart_entries t p m hp hm hx hy
  have e (a b : ℝ) := (k a b).2.1
  obtain ⟨h₁, h₂⟩ := mixed_derivative t (dot eA m) (dot eB m) _ _ (phase_unit hp hm hx hy)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mixed_entry _ h]
    simp only [chartMetric_symm t 0 p _ (torusV p m) (torusU p m), e]
    exact h₁
  · rw [mixed_entry _ h]
    simp only [add_comm (_ • torusV p m), e]
    exact h₂
  · apply perpendicular_entry _ h _ _ (a := (9/8 - t^3*(dot eA m)^2)*(speed 0)^2)
    intro s
    simpa only [zero_smul, add_zero] using (k s 0).2.2
  · apply perpendicular_entry _ h _ _ (a := 9/8*(speed 0)^2)
    intro s
    simpa only [zero_smul, zero_add] using (k 0 s).1

end Hopf.Ambient.Deformation
