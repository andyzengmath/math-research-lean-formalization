import Hopf.ProfilePoles
import Hopf.ProfileAdapted
import Hopf.ProfileDisk

/-!
# Angular and tilt coordinates near each equatorial plane
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Cheeger.Parametric

theorem axis_at_equator (z : Axes) (h : Equatorial (anchorPlane z)) :
    z.val.2 = eC ∨ z.val.2 = -eC := by
  let x := z.val.1.1
  let m := z.val.2
  have ht := (heightSq_zero (origin z.val)).mp
    ((equatorial_iff (center z.val z.property)).mp h)
  have hp : dot x eC = 0 := (dot_comm x _).trans ht.1.1
  have hv : dot (cross x m) eC = 0 := by
    have he : (origin z.val).2.1.1 = cross x m := by
      simp [origin, dColumn, torusVector, axial, cross, scale3, x, m]
      ring_nf
      simp
    rw [dot_comm,← he]
    exact ht.2.1.1
  let k := dot m eC
  have hs : k • m = eC := by
    have he := orthogonal_expansion z.property.1.1 z.property.2.1
      ((dot_comm _ _).trans z.property.2.2.1) hp
    change k • m + dot (cross x m) eC • cross x m = eC at he
    simpa only [hv, zero_smul, add_zero] using he
  have d (v w : Vec) : dot v (k • w) = k * dot v w := dot_scale_right _ _ _
  have hk : k^2 = 1 := calc
    _ = dot (k • m) (k • m) := by
      rw [d, dot_comm (k • m) m, d, z.property.2.1]
      ring
    _ = _ := by rw [hs]; norm_num [eC,dot]
  rcases sq_eq_one_iff.mp hk with h₁ | h₂
  · left; simpa [h₁] using hs
  · right; simpa [h₂] using congrArg Neg.neg hs

theorem north_axis {P : Plane} (h : Equatorial P) :
    ∃ z : Axes, anchorPlane z = P ∧ z.val.2 = eC := by
  have hf : Flat P := ⟨eC,by norm_num [dot,eC],h⟩
  obtain ⟨z,rfl⟩ := (anchorPlane_iff P).mp hf
  rcases axis_at_equator z h with h₁ | h₂
  · exact ⟨z,rfl,h₁⟩
  · exact ⟨reverseAxis z,(anchor_fibers _ _).mpr (.inr rfl),by
      change -z.val.2 = eC
      rw [h₂,neg_neg]⟩

/-- The representative with positive third coordinate has two independent tilt
coordinates, and the separation of the two longitudes is independent of them. -/
theorem angular_chart {P : Plane} (h : Equatorial P) :
    ∃ (z : Axes) (e : OpenPartialHomeomorph Axes Four) (u v : ℝ),
      anchorPlane z = P ∧ AxisChart e ∧ z ∈ e.source ∧ e z = (u,v,0,0) ∧
        ∀ᶠ x in 𝓝 (u,v,(0 : ℝ),(0 : ℝ)),
          (e.symm x).val = polar x ∧
          tiltSq (e.symm x).val = x.2.2.1^2 + x.2.2.2^2 ∧
          dot (e.symm x).val.1.1 (e.symm x).val.1.2 = Real.cos (x.2.1 - x.1) := by
  obtain ⟨z,hp,hz⟩ := north_axis h
  obtain ⟨u,v,hu⟩ := polar_pole z.property hz
  obtain ⟨c,hc,hs⟩ := axis_chart z
  have hl := polar_laws u v
  obtain ⟨e,he,h₀,hi,hf⟩ := adapted_chart z hc hs.1 (hs.2 z hc) polar _ hu
    (hl.mono fun _ hx ↦ ⟨hx.1,hx.2.1⟩) (polar_injective u v)
  have ht : (u,v,(0 : ℝ),(0 : ℝ)) ∈ e.target := h₀ ▸ e.map_source he
  refine ⟨z,e,u,v,hp,⟨?_,hf⟩,he,h₀,?_⟩
  · intro y hy
    apply (hi y hy).2.congr_of_eventuallyEq
    exact (e.open_target.eventually_mem hy).mono fun x hx ↦ (hi x hx).1
  filter_upwards [e.open_target.eventually_mem ht,hl] with x hx ha
  rw [(hi x hx).1]
  refine ⟨rfl,?_,ha.2.2.2⟩
  simp [tiltSq, ha.2.2.1, dot, eA, eB]

end Hopf.Ambient.Reduction
