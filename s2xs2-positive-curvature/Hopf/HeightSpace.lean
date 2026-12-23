import Hopf.FrameDimension
import Hopf.SphereEquations
import Hopf.VerticalError

/-!
# Height coordinates on equatorial frame velocities

At an equatorial frame, vertical lifts split the height map on the space of frame velocities.
Its six-dimensional kernel consists of the velocities with all six heights zero.
-/

noncomputable section

namespace Hopf.Ambient.Deformation

open Cheeger

/-- The vertical coordinates of the base and of both columns, grouped by sphere. -/
def heights : Columns →ₗ[ℝ] E where
  toFun w := ((zs w.1, zs w.2.1, zs w.2.2), (zt w.1, zt w.2.1, zt w.2.2))
  map_add' u v := by ext <;> simp [zs, zt, eC, dot]
  map_smul' c w := by ext <;> simp [zs, zt, eC, dot]

/-- Place six prescribed heights on the vertical axes of the two spheres. -/
def liftHeights : E →ₗ[ℝ] Columns where
  toFun v := ((v.1.1 • eC, v.2.1 • eC), (v.1.2.1 • eC, v.2.2.1 • eC),
    (v.1.2.2 • eC, v.2.2.2 • eC))
  map_add' u v := by ext <;> simp [eC]
  map_smul' c v := by ext <;> simp [eC]

/-- Velocities of ordered frames for which all six height derivatives vanish. -/
def equatorSpace (z : Frame ℝ) : Submodule ℝ Columns :=
  frameSpace z ⊓ LinearMap.ker heights

theorem heights_lift (u : E) : heights (liftHeights u) = u := by
  ext <;> simp [heights, liftHeights, zs, zt, dot, eC]

theorem heightSq_eq (w : Columns) : heightSq w = dot6 (heights w) (heights w) := by
  dsimp [heightSq, verticalSq, heights, dot6, dot]
  ring

theorem heights_zero (w : Columns) : heights w = 0 ↔ heightSq w = 0 := by
  rw [heightSq_zero]
  simp only [heights, LinearMap.coe_mk, AddHom.coe_mk, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    aligned, zs, zt]
  tauto

/-- The six linearized unit and tangency equations characterize realized frame velocities. -/
theorem frameSpace_eq_kernel (z : Frame ℝ) :
    frameSpace z = LinearMap.ker (constraintMap z.p z.u z.v) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · intro w hw
    obtain ⟨x, hx, rfl, rfl⟩ := mem_frameSpace.mp hw
    have hd := ((columns_smooth_iff x).mpr hx).differentiableAt (by simp)
    have he (s : ℝ) : sphereEquations (columns (x s)) = 0 :=
      (sphereEquations_zero _).mpr ⟨(x s).hp, (x s).hu, (x s).hv⟩
    have h := (sphereEquations_deriv hd.hasDerivAt).deriv
    simp only [he, deriv_const] at h
    exact LinearMap.mem_ker.mpr (by simpa only [columns, frameSpeed] using h.symm)
  · exact (finrank_frameSpace z).trans (finrank_flagSpace z.hp z.hu z.hv).symm

theorem lift_in_frame {z : Frame ℝ} (hz : heightSq (columns z) = 0) (v : E) :
    liftHeights v ∈ frameSpace z := by
  obtain ⟨⟨hp₁, hp₂⟩, ⟨hu₁, hu₂⟩, ⟨hv₁, hv₂⟩⟩ := (heightSq_zero _).mp hz
  simp only [columns, dot, eC, zero_mul, one_mul, zero_add] at hp₁ hp₂ hu₁ hu₂ hv₁ hv₂
  rw [frameSpace_eq_kernel, LinearMap.mem_ker]
  ext <;> simp [constraintMap, liftHeights, dot, eC, hp₁, hp₂, hu₁, hu₂, hv₁, hv₂]

theorem equator_dimension {z : Frame ℝ} (hz : heightSq (columns z) = 0) :
    Module.finrank ℝ (equatorSpace z) = 6 := by
  let f := heights.domRestrict (frameSpace z)
  have hs : Function.Surjective f :=
    fun v ↦ ⟨⟨liftHeights v, lift_in_frame hz v⟩, heights_lift v⟩
  have hk : Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ (equatorSpace z) :=
    ((LinearMap.ker heights).submoduleOfEquivInf (frameSpace z)).finrank_eq
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, hk, finrank_frameSpace] at h
  have hE : Module.finrank ℝ E = 6 := by norm_num [E, V6, V3, Module.finrank_prod]
  omega

end Hopf.Ambient.Deformation
