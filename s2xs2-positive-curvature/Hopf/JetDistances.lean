import Hopf.KernelTaylor
import Hopf.ShearJets

/-!
# Comparison with the two tangent spaces

The level equations use one screen fixed at the original limiting frame.
Their derivative remains onto near the limit. At a nearby equatorial
center its kernel is precisely the space of background flat velocities.
-/

noncomputable section
open Filter
open scoped Topology ContDiff
namespace Hopf.Ambient.Deformation
open Cheeger

attribute [local irreducible] sec heightSq baseValue

theorem flat_level_zero (p : E) (m : Vec) {e : Frame ℝ} (he : OnTorus e) :
    levelEquations p m (columns e) = 0 := by
  rw [level_frame, (areaTriple_zero_iff e).mpr ((background_zero_iff_torus e).mpr he), map_zero]
  rfl

/-- Residual in the four extra level equations, with the screen held fixed. -/
def flatResidual (z : Frame ℝ) (q : Columns) : ℝ := ‖levelEquations z.p eC q‖

theorem residual_energy (z : Frame ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ normalFrames, flatResidual z q ^ 2 ≤ C * baseValue 0 q := by
  let L := (screen z.p eC).toContinuousLinearMap
  refine ⟨‖L‖^2+1, by positivity, ?_⟩
  intro q hq
  let x : Frame ℝ := ⟨q.1,q.2.1,q.2.2,hq.1,hq.2.1,hq.2.2.1,normal_frame _ hq⟩
  have b : baseValue 0 q = 18 * sec 0 0 x := by rw [baseValue]; exact curve_zero 0 x
  have k : flatResidual z q ≤ ‖L‖ * ‖areaTriple x‖ := by
    change ‖levelEquations z.p eC (columns x)‖ ≤ _
    rw [level_frame, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact L.le_opNorm _
  have hcurv := background_nonneg x
  have h := (area_norm_sq_le (areaTriple x)).trans (background_lower (x := x) hq)
  rw [b]
  calc
    flatResidual z q ^ 2 ≤ (‖L‖ * ‖areaTriple x‖)^2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr k
    _ = ‖L‖^2 * ‖areaTriple x‖^2 := mul_pow _ _ _
    _ ≤ ‖L‖^2 * (3 * sec 0 0 x) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (by linarith only [hcurv]) (by positivity) (by positivity)

/-- Two approximations to the same displacement from the equatorial center. -/
def TangentBounds (C : ℝ) (e : Frame ℝ) (q : Columns) (s : ℝ) : Prop :=
  let w := q - columns e
  (∃ u ∈ frameSpace e, ‖w - u‖ ≤ C * ‖w‖^2) ∧
  (∃ v ∈ torusSpace e, ‖w - v‖ ≤ C * (s + ‖w‖^2))

theorem tangent_bounds {z : Frame ℝ} (hz : heightSq (columns z) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : Columns × Columns in 𝓝 (columns z,columns z),
      p.2 ∈ normalFrames → ∀ e : Frame ℝ, columns e = p.1 → heightSq (columns e) = 0 →
        TangentBounds C e p.2 (flatResidual z p.2) := by
  obtain ⟨hp,hu,hv⟩ := (heightSq_zero _).mp hz
  have hc : dot (eC : Vec) eC = 1 := by norm_num [eC, dot]
  have hs := level_smooth z.p eC (q := columns z) (denominator_pos z.p z.hp).ne'
  have onto := level_surjective (z := z) hc hp hu hv
  obtain ⟨A,hA,near⟩ := approximate_kernel (sphereEquations_smooth _) (sphereEquations_surjective z)
  obtain ⟨B,hB,flat⟩ := approximate_kernel hs onto
  refine ⟨A+B, add_pos hA hB, ?_⟩
  filter_upwards [near,flat] with p hn hf
  intro hq e eq he
  rw [← eq] at hn hf
  obtain ⟨u,eu,bu⟩ := hn.2
  obtain ⟨v,ev,bv⟩ := hf.2
  have ok := equatorial_torus he
  refine ⟨⟨u,?_,?_⟩,⟨v,?_,?_⟩⟩
  · rw [frameSpace_eq_kernel, LinearMap.mem_ker]
    exact (sphereEquations_fderiv (columns e) u).symm.trans eu
  · rw [(sphereEquations_zero (columns e)).mpr ⟨e.hp,e.hu,e.hv⟩,
      (sphereEquations_zero p.2).mpr ⟨hq.1,hq.2.1,hq.2.2.1⟩, sub_self, norm_zero, zero_add] at bu
    exact bu.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) (sq_nonneg _))
  · rw [← level_kernel_of_surjective z.p eC ok hf.1]
    exact LinearMap.mem_ker.mpr ev
  · rw [flat_level_zero _ _ ok, sub_zero] at bv
    exact bv.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (by positivity))

end Hopf.Ambient.Deformation
