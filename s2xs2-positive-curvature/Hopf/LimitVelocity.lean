import Hopf.LimitFlow

/-!
# Tangent velocity and radial acceleration
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

private def twist (p w x : E) : E :=
  (cross (cross p.1 w.1) x.1, cross (cross p.2 w.2) x.2)

private theorem derivative (t : ℝ) (p w x : E) (s : ℝ) :
    HasDerivAt (fun a ↦ flow t p w a x)
      (flow t p w s (twist p w x) + orbit (flow t p w s x) (t • orbitAdj p w)) s := by
  let b := t • orbitAdj p w
  have chain (m z : Vec) :
      HasDerivAt (fun a ↦ spin b a (spin m a z))
        (spin b s (spin m s (cross m z)) + cross b (spin b s (spin m s z))) s := by
    have h : HasDerivAt (fun a ↦ spin m a z) (spin m s (cross m z)) s := by
      simpa [infinitesimal] using (spin_deriv m s).clm_apply (hasDerivAt_const s z)
    apply ((spin_deriv' b s).clm_apply h).congr_deriv
    rw [add_comm]
    rfl
  exact (chain (cross p.1 w.1) x.1).prodMk (chain (cross p.2 w.2) x.2)

private theorem triple (x y : Vec) :
    cross (cross x y) x = dot x x • y - dot x y • x := by
  ext <;> simp [cross,dot] <;> ring

variable {p w : E}

theorem flow_position (t : ℝ) (hp : unitSphereProduct p) (hw : tangentAt p w) (s : ℝ) :
    HasDerivAt (fun a ↦ flow t p w a p)
      (flow t p w s w + orbit (flow t p w s p) (t • orbitAdj p w)) s := by
  have e : twist p w p = w := by simp [twist, triple, hp.1, hp.2, hw.1, hw.2]
  simpa only [e] using derivative t p w p s

theorem flow_acceleration (t : ℝ) (p w : E) (hw : tangentAt p w) (s : ℝ) :
    ∃ n : E, HasDerivAt (fun a ↦ flow t p w a w)
      (orbit (flow t p w s w) (t • orbitAdj p w) + n) s ∧
      ∀ u, tangentAt (flow t p w s p) u → dot6 n u = 0 := by
  refine ⟨flow t p w s (twist p w w), (derivative t p w w s).congr_deriv
    (add_comm _ _), ?_⟩
  intro u hu
  have n (x y : Vec) (h : dot x y = 0) : cross (cross x y) y = (-dot y y) • x := by
    have e : cross (cross x y) y = dot x y • y - dot y y • x := by
      ext <;> simp [cross,dot] <;> ring
    simp [e, h]
  have e : flow t p w s (twist p w w) =
      ((-dot w.1 w.1) • (flow t p w s p).1,(-dot w.2 w.2) • (flow t p w s p).2) := by
    simp [flow, turn, twist, n _ _ hw.1, n _ _ hw.2]
  have pair (a : ℝ) (x y : Vec) : dot (a • x) y = a * dot x y := by
    rw [dot_comm, dot_comm x]
    exact dot_scale_right _ _ _
  rw [e]
  simp only [dot6, pair, hu.1, hu.2, mul_zero, add_zero]

theorem flow_initial (t : ℝ) (hp : unitSphereProduct p) (v : E) :
    HasDerivAt (fun s : ℝ ↦ flow t p w s (p + s • v))
      ((w - (dot p.1 w.1 • p.1,dot p.2 w.2 • p.2) + orbit p (t • orbitAdj p w)) + v) 0 := by
  have z : twist p w p = w - (dot p.1 w.1 • p.1,dot p.2 w.2 • p.2) := by
    apply Prod.ext <;> simp [twist, triple, hp.1, hp.2]
  have d := derivative t p w p 0
  rw [z, flow_zero, flow_zero] at d
  have dy : HasDerivAt (fun s : ℝ ↦ s • flow t p w s v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).fun_smul (derivative t p w v 0)
  simp only [map_add, map_smul]
  exact d.fun_add dy

end Hopf.Ambient.Cheeger.Parametric.Comparison
