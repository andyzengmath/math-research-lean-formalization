import Hopf.FlagVelocity

/-!
# The space of infinitesimal sphere flags

The differential of the six flag equations is onto at every tangent pair of momenta over a
unit sphere pair. Its kernel is the space of flag rates. The three angular area rates also
define a linear map on the ambient space of velocities.
-/

noncomputable section

namespace Hopf.Ambient.Cheeger

def constraintMap (p A B : E) : (E × E × E) →ₗ[ℝ] E where
  toFun w :=
    ((dot p.1 w.1.1, dot w.1.1 A.1 + dot p.1 w.2.1.1, dot w.1.1 B.1 + dot p.1 w.2.2.1),
     (dot p.2 w.1.2, dot w.1.2 A.2 + dot p.2 w.2.1.2, dot w.1.2 B.2 + dot p.2 w.2.2.2))
  map_add' u v := by
    ext <;> simp [dot] <;> ring
  map_smul' c w := by
    ext <;> simp [dot, smul_eq_mul] <;> ring

/-- Velocities satisfying the linearized sphere and momentum tangency constraints. -/
def flagSpace (p A B : E) : Submodule ℝ (E × E × E) :=
  LinearMap.ker (constraintMap p A B)

theorem mem_flagSpace {p A B : E} {w : E × E × E} :
    w ∈ flagSpace p A B ↔ flagRate p A B w.1 w.2.1 w.2.2 := by
  rw [flagSpace, LinearMap.mem_ker]
  simp only [constraintMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.ext_iff, Prod.fst_zero,
    Prod.snd_zero, flagRate, tangentAt, tangentRate]
  tauto

theorem constraint_surjective {p A B : E} (hp : unitSphereProduct p)
    (hA : tangentAt p A) (hB : tangentAt p B) : Function.Surjective (constraintMap p A B) := by
  rintro ⟨⟨s, t, u⟩, ⟨v, w, z⟩⟩
  refine ⟨((s • p.1, v • p.2), (t • p.1, w • p.2), (u • p.1, z • p.2)), ?_⟩
  have hr (x y : Vec) (c : ℝ) : dot x (c • y) = c * dot x y := dot_scale_right c x y
  have hl (x y : Vec) (c : ℝ) : dot (c • x) y = c * dot x y := by
    rw [dot_comm, hr, dot_comm y x]
  ext <;> simp [constraintMap, hr, hl, hp.1, hp.2, hA.1, hA.2, hB.1, hB.2]

theorem finrank_flagSpace {p A B : E} (hp : unitSphereProduct p)
    (hA : tangentAt p A) (hB : tangentAt p B) :
    Module.finrank ℝ (flagSpace p A B) = 12 := by
  have hr := (constraintMap p A B).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (constraint_surjective hp hA hB), finrank_top] at hr
  have hE : Module.finrank ℝ E = 6 := by
    norm_num [E, V6, V3, Module.finrank_prod]
  have hDom : Module.finrank ℝ (E × E × E) = 18 := by
    norm_num [E, V6, V3, Module.finrank_prod]
  rw [hE, hDom] at hr
  exact Nat.add_left_cancel (n := 6) hr

/-- Derivatives of the two sphere areas and the rotation area in an ambient flag velocity. -/
def areaRateMap (A B : E) : (E × E × E) →ₗ[ℝ] Total where
  toFun w := areaRate A B w.2.1 w.2.2
  map_add' u v := by
    ext <;> simp [areaRate, crossRate, cross, smul_eq_mul] <;> ring
  map_smul' c w := by
    ext <;> simp [areaRate, crossRate, cross, smul_eq_mul] <;> ring

theorem areaRateMap_apply (A B : E) (w : E × E × E) :
    areaRateMap A B w = areaRate A B w.2.1 w.2.2 := rfl

end Hopf.Ambient.Cheeger
