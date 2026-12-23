import Hopf.FlagDifferential
import Hopf.FrameRealization
import Hopf.FlagRange
import Hopf.AreaScreen

/-!
# The area differential has rank four

Work directly on ordered, independent frames. The set of area velocities of
smooth frame germs is the range of a linear injection of four real parameters.
The two sphere velocities lie in different components of the product, even
when the two base points are equal or antipodal.
-/

noncomputable section
namespace Hopf.Ambient.Cheeger

attribute [local irreducible] flags flagSpeed areaSpeed

theorem areaSpeed_range {z : Frame ℝ} {m : Vec} (hm : dot m m = 1) (hp : aligned m z.p)
    (hu : aligned m z.u) (hv : aligned m z.v) (w : Total) :
    (∃ x : ℝ → Frame ℝ, FrameCurve x ∧ x 0 = z ∧ areaSpeed x = w) ↔ transverse z.p m w := by
  obtain ⟨a, b, c, d, hA, hB, hD⟩ := flag_basis hm hp hu hv
  have he := areaRate_range z.hp hm hp hD w
  rw [← hA, ← hB] at he
  rw [← he]
  constructor
  · rintro ⟨x, hx, h, rfl⟩
    rw [areaSpeed_eq hx, h]
    have val := flagSpeed_valid hx
    rw [h] at val
    exact ⟨_, _, _, val, rfl⟩
  · rintro ⟨dp, dA, dB, ht, rfl⟩
    obtain ⟨x, hx, h₀, hv⟩ := flagSpeed_realized ht
    exact ⟨x, hx, h₀, by rw [areaSpeed_eq hx, h₀, hv]⟩

/-- Use the first great-circle frame to coordinatize the rotation velocity. -/
def transverseMap (p : E) (m : Vec) : Four →ₗ[ℝ] Total where
  toFun t := ((t.1 • p.1, t.2.1 • p.2), t.2.2.1 • p.1 + t.2.2.2 • cross m p.1)
  map_add' u v := by ext <;> simp <;> ring
  map_smul' k u := by ext <;> simp <;> ring

private theorem dot_linear (u x y : Vec) (a b : ℝ) :
    dot u (a • x + b • y) = a * dot u x + b * dot u y := by
  simp [dot]
  ring

private theorem orthogonal_frame {m x : Vec} (hm : dot m m = 1) (hx : dot x x = 1)
    (h : dot m x = 0) :
    dot x (cross m x) = 0 ∧ dot (cross m x) (cross m x) = 1 := by
  have hh : dot (cross m x) (cross m x) = dot m m * dot x x - (dot m x)^2 := by
    simp only [dot, cross]
    ring
  exact ⟨by simp only [cross, dot]; ring, by rw [hh, hm, hx, h]; norm_num⟩

theorem screen_left_inverse {p : E} {m : Vec} (hp : unitSphereProduct p)
    (hm : dot m m = 1) (ha : aligned m p) :
    Function.LeftInverse (screen p m) (transverseMap p m) := by
  obtain ⟨h, k⟩ := orthogonal_frame hm hp.1 ha.1
  intro x
  have mul (u v : Vec) (r : ℝ) : dot u (r • v) = r * dot u v := dot_scale_right r u v
  simp [screen, transverseMap, mul, dot_linear, hp.1, hp.2, h, k, dot_comm (cross m p.1) p.1]

theorem transverseMap_injective {p : E} {m : Vec} (hp : unitSphereProduct p)
    (hm : dot m m = 1) (ha : aligned m p) : Function.Injective (transverseMap p m) :=
  (screen_left_inverse hp hm ha).injective

theorem orthogonal_expansion {m x w : Vec} (hm : dot m m = 1) (hx : dot x x = 1)
    (ha : dot m x = 0) (hw : dot m w = 0) :
    dot x w • x + dot (cross m x) w • cross m x = w := by
  have h : dot m m • cross x w =
      dot (cross m x) w • m + dot m x • cross m w + dot m w • cross x m := by
    ext <;> simp [cross, dot] <;> ring
  rw [hm, one_smul, ha, hw, zero_smul, zero_smul, add_zero, add_zero] at h
  have k : dot x w • x + cross (cross x w) x = dot x x • w := by
    ext <;> simp [cross, dot] <;> ring
  rw [h, hx, one_smul] at k
  refine Eq.trans ?_ k
  congr 1
  ext <;> simp [cross] <;> ring

theorem transverseMap_range {p : E} {m : Vec} (hp : unitSphereProduct p)
    (hm : dot m m = 1) (ha : aligned m p) (w : Total) :
    w ∈ LinearMap.range (transverseMap p m) ↔ transverse p m w := by
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨⟨t.1, rfl⟩, ⟨t.2.1, rfl⟩, ?_⟩
    have h : dot m (cross m p.1) = 0 := by simp only [dot, cross]; ring
    simp [transverseMap, dot_linear, ha.1, h]
  · rintro ⟨⟨a, h₁⟩, ⟨b, h₂⟩, h₃⟩
    exact ⟨(a, b, dot p.1 w.2, dot (cross m p.1) w.2),
      Prod.ext (Prod.ext h₁.symm h₂.symm) (orthogonal_expansion hm hp.1 ha.1 h₃)⟩

/-- The velocities attained by genuine frame curves form a four-dimensional subspace. -/
theorem area_rank_four {z : Frame ℝ} (hz : OnTorus z) :
    ∃ W : Submodule ℝ Total, Module.finrank ℝ W = 4 ∧
      ∀ w, w ∈ W ↔ ∃ x : ℝ → Frame ℝ, FrameCurve x ∧ x 0 = z ∧ areaSpeed x = w := by
  obtain ⟨m, hm, hp, hu, hv⟩ := hz
  refine ⟨LinearMap.range (transverseMap z.p m), ?_, fun w ↦ ?_⟩
  · rw [LinearMap.finrank_range_of_inj (transverseMap_injective z.hp hm hp)]
    simp [Module.finrank_prod]
  · rw [transverseMap_range z.hp hm hp, areaSpeed_range hm hp hu hv]

end Hopf.Ambient.Cheeger
