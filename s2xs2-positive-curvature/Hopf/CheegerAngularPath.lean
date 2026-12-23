import Hopf.CheegerAction
import Hopf.SurfaceSpin

/-!
# Smooth paths with prescribed angular velocity

A cyclic permutation carries rotations about the second axis to rotations about the
other two axes. The derivative of the product at the identity adds their velocities.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Cheeger.Parametric

private abbrev Realized (w : Vec) : Prop :=
  ∃ A : ℝ → End3, angularPath A (ContinuousLinearMap.id ℝ Vec) w ∧ ContDiff ℝ ∞ A

private def secondAxis (s : ℝ) : End3 :=
  LinearMap.toContinuousLinearMap {
    toFun := Surface.spin3 s
    map_add' := Surface.spin3_add s
    map_smul' := Surface.spin3_smul s }

private theorem realized_second (a : ℝ) : Realized (a • eB) := by
  let A := fun s : ℝ ↦ secondAxis (s * a)
  have smooth : ContDiff ℝ ∞ A := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    apply smooth_operator
    change ContDiffAt ℝ ∞ (fun z : ℝ × Vec ↦ Surface.spin3 (z.1 * a) z.2) _
    fun_prop
  refine ⟨A, ⟨fun s ↦ ⟨Surface.spin3_dot (s * a), Surface.spin3_cross (s * a)⟩, ?_, ?_⟩, smooth⟩
  · apply ContinuousLinearMap.ext
    intro x
    change Surface.spin3 (0 * a) x = x
    simp [Surface.spin3]
  · have d := (smooth.differentiable (by simp) 0).hasDerivAt
    apply d.congr_deriv
    apply ContinuousLinearMap.ext
    intro x
    have d₁ := d.clm_apply (hasDerivAt_const (0 : ℝ) x)
    have d₂ := (Surface.spin3_hasDerivAt 0 x).scomp_of_eq 0
      ((hasDerivAt_id' (0 : ℝ)).mul_const a) (by simp)
    have eqn := d₁.unique d₂
    simpa [infinitesimal, Surface.spin3, eB, cross, smul_eq_mul] using eqn

private def cycleAxes : End3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x ↦ (x.2.1, x.2.2, x.1)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

private theorem cycle_rotation : Rotation3 cycleAxes := by
  constructor
  · intro x y
    change x.2.1 * y.2.1 + x.2.2 * y.2.2 + x.1 * y.1 = dot x y
    unfold dot
    ring
  · intro x y
    rfl

private theorem realized_cycle {w : Vec} (h : Realized w) : Realized (cycleAxes w) := by
  obtain ⟨A, hA, hs⟩ := h
  have hc := left_translation cycle_rotation (right_translation cycle_rotation hA)
  have cancel : cycleAxes.comp ((ContinuousLinearMap.id ℝ Vec).comp cycleAxes.inverse) =
      ContinuousLinearMap.id ℝ Vec := ContinuousLinearMap.ext (rotation_right cycle_rotation)
  rw [cancel] at hc
  exact ⟨_, hc, contDiff_const.clm_comp (hs.clm_comp contDiff_const)⟩

private theorem realized_add {u v : Vec} (hu : Realized u) (hv : Realized v) :
    Realized (u + v) := by
  obtain ⟨A, hA, hs⟩ := hu
  obtain ⟨B, hB, ht⟩ := hv
  refine ⟨fun s ↦ (A s).comp (B s),
    ⟨fun s ↦ rotation_comp (hA.1 s) (hB.1 s), by simp [hA.2.1, hB.2.1], ?_⟩, hs.clm_comp ht⟩
  apply (hA.2.2.clm_comp hB.2.2).congr_deriv
  rw [hA.2.1, hB.2.1]
  apply ContinuousLinearMap.ext
  intro x
  change cross u x + cross v x = cross (u + v) x
  ext <;> simp [cross] <;> ring

/-- Each left angular velocity is the velocity of a globally smooth path of rotations. -/
theorem angular_realized {R : End3} (hR : Rotation3 R) (w : Vec) :
    ∃ A : ℝ → End3, angularPath A R w ∧ ContDiff ℝ ∞ A := by
  have hx := realized_cycle (realized_second w.1)
  have hy := realized_second w.2.1
  have hz := realized_cycle (realized_cycle (realized_second w.2.2))
  have h := realized_add (realized_add hx hy) hz
  have decomp : cycleAxes (w.1 • eB) + w.2.1 • eB +
      cycleAxes (cycleAxes (w.2.2 • eB)) = w := by
    ext <;> simp [cycleAxes, eB, smul_eq_mul]
  rw [decomp] at h
  obtain ⟨A, hA, hs⟩ := h
  exact ⟨_, by simpa using left_translation hR hA, contDiff_const.clm_comp hs⟩

end Hopf.Ambient.Cheeger.Parametric
