module

public import GlobalResolutions.PauseMap
public import GlobalResolutions.PauseBounds
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

/-!
# Differential of the time change

Each sample moves along one of two affine branches. Their linear
parts agree, so the full determinant depends only on the dimensions.
-/

open Filter
open scoped Topology

namespace GlobalResolutions.Kernel.Pause

variable {m : ℕ} (N : ℕ) (j : Fin (m + 1))

theorem scale_apply (m : ℕ) (w : Times N × Times m) :
    scale N m w = (speed m • w.1, w.2) := rfl

/-- The derivative is the same on every combination of moving branches. -/
theorem hasFDerivAt_collapse {w : Times N × Times m} (hw : ∀ i, w.1 i ∈ moving j) :
    HasFDerivAt (collapse N j) (scale N m) w := by
  let b : Times N := fun i => if w.1 i < start j then 0 else -(1 / (m + 1 : ℝ))
  have he : ∀ᶠ z in 𝓝 w, ∀ i, erase j (z.1 i) = b i + speed m * z.1 i := by
    refine eventually_all.mpr fun i => ?_
    have h : Continuous (fun z : Times N × Times m => z.1 i) :=
      (continuous_apply i).comp continuous_fst
    rcases hw i with hl | hr
    · filter_upwards [h.continuousAt.eventually_lt_const hl] with z hz
      rw [erase_left hz, show b i = 0 from ite_eq_left hl, zero_add]
    · filter_upwards [h.continuousAt.eventually_const_lt hr] with z hz
      rw [erase_right hz, show b i = _ from ite_eq_right ((start_lt_stop j).trans hr).not_gt,
        sub_eq_add_neg, add_comm]
  refine ((scale N m).hasFDerivAt.const_add (b, 0)).congr_of_eventuallyEq ?_
  filter_upwards [he] with z hz
  exact Prod.ext (funext hz) (zero_add z.2).symm

/-- There is one factor of the speed per time, and none from the heights. -/
theorem det_scale (m : ℕ) : (scale N m).det = speed m ^ N := by
  change LinearMap.det ((speed m • (LinearMap.id : Times N →ₗ[ℝ] Times N)).prodMap
    (LinearMap.id : Times m →ₗ[ℝ] Times m)) = _
  rw [LinearMap.det_prodMap, LinearMap.det_smul]
  simp [Times]

end GlobalResolutions.Kernel.Pause
