module

public import GlobalResolutions.UpperClock
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section

/-!
# Rescaling the two time blocks

Work on the product of the two smaller parameter spaces. Only the
time coordinates change. The permutation placing all the times
before the heights is a separate measure-preserving map.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.Upper

/-- Place the two ordered time tuples in their respective subintervals. -/
def rescale (l r a b : ℕ) (c : ℝ) (w : (Times l × Times a) × (Times r × Times b)) :
    (Times l × Times a) × (Times r × Times b) :=
  ((frontTime c ∘ w.1.1, w.1.2), (backTime c ∘ w.2.1, w.2.2))

/-- Scale the times of one block and keep its heights. -/
def timeScale (N d : ℕ) (s : ℝ) : Times N × Times d →L[ℝ] Times N × Times d :=
  (s • ContinuousLinearMap.id ℝ (Times N)).prodMap (ContinuousLinearMap.id ℝ (Times d))

/-- The linear part of the affine change of variables. -/
def dilation (l r a b : ℕ) (c : ℝ) :
    (Times l × Times a) × (Times r × Times b) →L[ℝ]
    (Times l × Times a) × (Times r × Times b) :=
  (timeScale l a (1 - c)).prodMap (timeScale r b c)

/-- Volume factor for l later times and r earlier times. -/
def weight (l r : ℕ) (c : ℝ) : ℝ := (1 - c) ^ l * c ^ r

variable (l r a b : ℕ) {c : ℝ}

theorem weight_pos (hc : c ∈ Ioo (0 : ℝ) 1) : 0 < weight l r c :=
  mul_pos (pow_pos (sub_pos.mpr hc.2) _) (pow_pos hc.1 _)

/-- The rescaling extends to a bijection of the ambient spaces. -/
theorem bijective_rescale (hc : c ∈ Ioo (0 : ℝ) 1) :
    Function.Bijective (rescale l r a b c) := by
  have hf : Function.Bijective (frontTime c) :=
    ((Equiv.mulLeft₀ (1 - c) (sub_pos.mpr hc.2).ne').trans (Equiv.addLeft c)).bijective
  have hb : Function.Bijective (backTime c) := (Equiv.mulLeft₀ c hc.1.ne').bijective
  exact (hf.comp_left.prodMap Function.bijective_id).prodMap
    (hb.comp_left.prodMap Function.bijective_id)

theorem hasFDerivAt_rescale (c : ℝ) (w : (Times l × Times a) × (Times r × Times b)) :
    HasFDerivAt (rescale l r a b c) (dilation l r a b c) w := by
  let shift : (Times l × Times a) × (Times r × Times b) := ((fun _ => c, 0), (0, 0))
  have he : rescale l r a b c = fun u => shift + dilation l r a b c u := by
    funext u
    change (_, (_, _)) = ((_, 0 + u.1.2), (0 + c • u.2.1, 0 + u.2.2))
    rw [zero_add, zero_add, zero_add]
    rfl
  rw [he]
  exact (dilation l r a b c).hasFDerivAt.const_add shift

theorem det_timeScale (N d : ℕ) (s : ℝ) : (timeScale N d s).det = s ^ N := by
  change LinearMap.det ((s • (LinearMap.id : Times N →ₗ[ℝ] Times N)).prodMap
    (LinearMap.id : Times d →ₗ[ℝ] Times d)) = _
  rw [LinearMap.det_prodMap, LinearMap.det_smul]
  simp [Times]

theorem det_dilation (c : ℝ) : (dilation l r a b c).det = weight l r c := by
  change LinearMap.det ((timeScale l a (1 - c)).toLinearMap.prodMap
    (timeScale r b c).toLinearMap) = _
  rw [LinearMap.det_prodMap]
  exact congrArg₂ (· * ·) (det_timeScale l a (1 - c)) (det_timeScale r b c)

end GlobalResolutions.Kernel.Upper
