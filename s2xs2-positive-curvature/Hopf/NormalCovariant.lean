import Hopf.NormalRiemann
import Hopf.NormalBlocks
import Hopf.NormalRaising

/-!
# The normal connection and its dual
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

/-- Normal component in the specified latitude frame. -/
def normalConnection (M : Tensor) (x i a : Param) : Param :=
  (gamma4 M (hor x) (hor i) (ver a)).2

variable {M : Tensor} {x : Param}

theorem connection_lower (h : Adapted M x) (i a : Param) :
    (coeff M x).B (normalConnection M x i a) = (coeff M x).U i a := by
  apply ContinuousLinearMap.ext
  intro z
  unfold normalConnection
  rw [h.B_symmetric, ← h.on_ver, h.symmetric.self_of_nhds (ver z), gamma4_lower h.invertible]
  rfl

theorem normalD_eq (h : Adapted M x) (i a b : Param) :
    normalD (coeff M x) i a b = (coeff M x).B (b + normalConnection M x i a) := by
  rw [normalD, map_add, connection_lower h]

theorem dualD_eq (h : Adapted M x) (i a : Param) (c c' : Cov) :
    dualD (coeff M x) i c c' a = c' a - c (normalConnection M x i a) := by
  rw [dualD_apply, ← connection_lower h, h.B_invertible.inverse_apply_self]

theorem dual_product (h : Adapted M x) {f : Param → Param} {c : Param → Cov}
    (hf : ContDiffAt ℝ ∞ f x) (hc : ContDiffAt ℝ ∞ c x) (i : Param) :
    d i (fun y ↦ c y (f y)) x =
      dualD (coeff M x) i (c x) (d i c x) (f x) +
        c x (d i f x + normalConnection M x i (f x)) := by
  have e := (hc.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hf.differentiableAt (by simp)).hasFDerivAt
  rw [dualD_eq h, map_add]
  apply (DFunLike.congr_fun e.fderiv i).trans
  change c x (d i f x) + d i c x (f x) = _
  ring

end Hopf.Ambient.Normal
