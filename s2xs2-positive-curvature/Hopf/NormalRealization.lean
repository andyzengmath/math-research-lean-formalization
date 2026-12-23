import Hopf.NormalArticle
import Hopf.NormalGraphShape
import Hopf.NormalCovariant

/-!
# Realizing the translated variation by a prescribed metric tensor
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

/-- The chosen normal columns specify an actual metric perturbation. -/
def realize (M : Tensor) (f : Param → Param) (w : Param → Columns) (χ : Param → ℝ) :=
  prescribe (fun y ↦ T (coeff M) f y + w y) χ

variable {M Q : Tensor} {x : Param} {f : Param → Param} {w : Param → Columns}
  {χ : Param → ℝ}

/-- The first variation and shifted polynomial for the same tensor. -/
theorem realized_translation (h : Adapted M x) (hq : Regular Q x)
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (hw : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ w y)
    (hc : ∀ᶠ z in 𝓝 (0 : Param), ContDiffAt ℝ ∞ χ z) (hz : χ 0 = 1) :
    let P := realize M f w χ
    TangentZero P x ∧ (D P =ᶠ[𝓝 x] fun y ↦ T (coeff M) f y + w y) ∧
      ∀ (v : Motion) (r : ℝ),
        let z := v + r • slope (f x)
        taylor (path M P Q x) (v,r) =
          1/2 * planeHessian M x z z + r * (L (coeff M x) w x z - comm (J (coeff M) f) x z) +
          r^2 * translationConstant (coeff M) f w x (curlQ Q x) := by
  have he : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (fun u ↦ T (coeff M) f u + w u) y := by
    filter_upwards [h.near, hf, hw] with y hy hfy hwy
    exact (hy.smooth_T hfy).add hwy
  obtain ⟨hp, hd⟩ := realizes_jet he hc hz
  exact ⟨hp, hd, rotation_translation h hp hq hf hw.self_of_nhds hd⟩

end Hopf.Ambient.Normal
