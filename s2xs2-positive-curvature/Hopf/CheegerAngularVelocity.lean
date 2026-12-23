import Hopf.CheegerRotation
import Hopf.FlagCurves

/-!
# Body angular velocity of a rotation path

At time zero the derivative of a rotation path sends each vector `x` to
`A 0 (cross w x)` for a unique vector `w`.
-/

noncomputable section

namespace Hopf.Ambient.Cheeger.Parametric

/-- The three cyclic off-diagonal entries of an endomorphism. -/
private def axial (U : End3) : Vec := ((U eB).2.2, (U eC).1, (U eA).2.1)

theorem infinitesimal_injective : Function.Injective infinitesimal := by
  apply Function.LeftInverse.injective (g := axial)
  intro w
  change ((cross w eB).2.2, (cross w eC).1, (cross w eA).2.1) = w
  simp [cross, eA, eB, eC]

private theorem end3_ext {U V : End3} (ha : U eA = V eA) (hb : U eB = V eB)
    (hc : U eC = V eC) : U = V := by
  apply ContinuousLinearMap.ext
  intro x
  have split : x.1 • eA + x.2.1 • eB + x.2.2 • (eC : Vec) = x := by
    ext <;> simp [eA, eB, eC, smul_eq_mul]
  calc
    U x = U (x.1 • eA + x.2.1 • eB + x.2.2 • eC) := congrArg U split.symm
    _ = V (x.1 • eA + x.2.1 • eB + x.2.2 • eC) := by
      simp only [map_add, map_smul, ha, hb, hc]
    _ = V x := congrArg V split

private theorem infinitesimal_axial {U : End3}
    (h : ∀ x y, dot (U x) y + dot x (U y) = 0) : infinitesimal (axial U) = U := by
  have haa := h eA eA
  have hbb := h eB eB
  have hcc := h eC eC
  have hab := h eA eB
  have hbc := h eB eC
  have hca := h eC eA
  simp [dot, eA, eB, eC] at haa hbb hcc hab hbc hca
  apply end3_ext <;> change cross (axial U) _ = _
  all_goals ext <;> simp [axial, cross, eA, eB, eC] <;> linarith

theorem angular_velocity {A : ℝ → End3} (hA : ∀ s, Rotation3 (A s))
    (hd : DifferentiableAt ℝ A 0) : ∃! w : Vec, angularPath A (A 0) w := by
  let U := (A 0).inverse.comp (deriv A 0)
  have cancel (x : Vec) : A 0 (U x) = deriv A 0 x := rotation_right (hA 0) _
  have eval (x : Vec) : HasDerivAt (fun s ↦ A s x) (deriv A 0 x) 0 := by
    simpa using hd.hasDerivAt.clm_apply (hasDerivAt_const (0 : ℝ) x)
  have skew (x y : Vec) : dot (U x) y + dot x (U y) = 0 := by
    rw [← (hA 0).isometry (U x) y, ← (hA 0).isometry x (U y), cancel, cancel]
    apply (derivDot (eval x) (eval y)).unique
    have h (s : ℝ) := (hA s).isometry x y
    simpa only [h] using hasDerivAt_const (0 : ℝ) (dot x y)
  have hder : (A 0).comp (infinitesimal (axial U)) = deriv A 0 := by
    rw [infinitesimal_axial skew]
    exact ContinuousLinearMap.ext cancel
  refine ⟨axial U, ⟨hA, rfl, hd.hasDerivAt.congr_deriv hder.symm⟩, ?_⟩
  intro w hw
  apply infinitesimal_injective
  apply ContinuousLinearMap.ext
  intro x
  apply (rotation_invertible (hA 0)).injective
  exact DFunLike.congr_fun ((hw.2.2.unique hd.hasDerivAt).trans hder.symm) x

end Hopf.Ambient.Cheeger.Parametric
