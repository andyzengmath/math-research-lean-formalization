import Hopf.ShearJets
import Hopf.SpatialSlice

/-!
# Linear time derivatives of the spatial slope

For a fixed order the derivative is a linear functional of the six
height rates. This lets us use different orders on different generators.
-/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Deformation
open Cheeger

theorem angular_normal (p : E) (hp : unitSphereProduct p) (hs : zs p = 0) (ht : zt p = 0) :
    columns (equatorFrame p hp hs ht) ∈ normalFrames := by
  let z := equatorFrame p hp hs ht
  have len {x : Vec} (hx : dot x x = 1) (h : dot eC x = 0) :
      dot (cross eC x) (cross eC x) = 1 := by
    have hc : dot (eC : Vec) eC = 1 := by norm_num [eC, dot]
    simpa only [crossSq,hc,hx,h,one_mul,zero_pow (by decide : 2 ≠ 0),sub_zero] using
      lagrange eC x
  refine ⟨hp,z.hu,z.hv,?_,?_,?_⟩
  · change dot6 (Eu p) (Eu p) = 1
    rw [Eu,dot6]
    dsimp only
    rw [len hp.1 hs]
    simp [zero3,dot]
  · change dot6 (Eu p) (Ev p) = 0
    simp [Eu,Ev,zero3,dot6,dot]
  · change dot6 (Ev p) (Ev p) = 1
    rw [Ev,dot6]
    dsimp only
    rw [len hp.2 ht]
    simp [zero3,dot]

private theorem smooth_slope {z : Frame ℝ} (hn : columns z ∈ normalFrames) (v : E) (k : ℕ) :
    ContDiffAt ℝ (k : ℕ∞ω) (shearSlope z (liftHeights v)) 0 := by
  have h := spatial_derivative_smooth (coefficients_smooth admissible_zero hn).2.1
  have t := h.comp (0 : ℝ) (f := fun t ↦ (t,columns z))
    (contDiffAt_id.prodMk contDiffAt_const)
  exact (t.clm_apply (g := fun _ ↦ liftHeights v) contDiffAt_const).of_le (by simp)

/-- Take the k-th derivative in time, evaluated on a vertical velocity. -/
def slopeJet {z : Frame ℝ} (hn : columns z ∈ normalFrames) (k : ℕ) : E →ₗ[ℝ] ℝ where
  toFun v := iteratedDeriv k (shearSlope z (liftHeights v)) 0
  map_add' u v := by
    have e : shearSlope z (liftHeights (u+v)) =
        shearSlope z (liftHeights u) + shearSlope z (liftHeights v) := by
      funext t
      simp only [shearSlope, map_add, Pi.add_apply]
    rw [e, iteratedDeriv_add (smooth_slope hn u k) (smooth_slope hn v k)]
  map_smul' a v := by
    have e : shearSlope z (liftHeights (a • v)) = a • shearSlope z (liftHeights v) := by
      funext t
      simp only [shearSlope, map_smul, Pi.smul_apply]
    rw [e, iteratedDeriv_const_smul (smooth_slope hn v k) a]
    rfl

theorem slopeJet_apply {z : Frame ℝ} (hn : columns z ∈ normalFrames) (k : ℕ) (v : E) :
    slopeJet hn k v = iteratedDeriv k (shearSlope z (liftHeights v)) 0 := rfl

end Hopf.Ambient.Deformation
