import Hopf.NormalEntries

/-!
# Raising indices of covectors normal to the torus
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

variable {M : Tensor} {x : Param}

theorem split_space (a : Space) : hor a.1 + ver a.2 = a := by
  change (a.1, (0 : Param)) + ((0 : Param), a.2) = a
  simp

theorem Adapted.B_symmetric (h : Adapted M x) (a b : Param) :
    (coeff M x).B a b = (coeff M x).B b a := h.symmetric.self_of_nhds (ver a) (ver b)

theorem Adapted.on_ver (h : Adapted M x) (a : Param) (b : Space) :
    M (hor x) (ver a) b = (coeff M x).B a b.2 := by
  refine (congrArg (M (hor x) (ver a)) (split_space b).symm).trans ?_
  rw [map_add, h.symmetric.self_of_nhds (ver a), h.orthogonal.self_of_nhds, zero_add]
  rfl

theorem Adapted.B_invertible (h : Adapted M x) : (coeff M x).B.IsInvertible := by
  have inj : Function.Injective (coeff M x).B := by
    intro a b hab
    have he : M (hor x) (ver a) = M (hor x) (ver b) := by
      apply ContinuousLinearMap.ext
      intro u
      rw [h.on_ver, h.on_ver, hab]
    have hi : ver a = ver b := by
      have inv := h.invertible
      exact (inv.inverse_apply_eq.mpr (rfl : M (hor x) (ver a) = _)).symm.trans
        (inv.inverse_apply_eq.mpr he)
    exact congrArg Prod.snd hi
  have dim : Module.finrank ℝ Param = Module.finrank ℝ Cov := by
    calc
      _ = Module.finrank ℝ (Param →ₗ[ℝ] ℝ) := Subspace.dual_finrank_eq.symm
      _ = _ := LinearMap.toContinuousLinearMap.finrank_eq
  let e := LinearEquiv.ofInjectiveOfFinrankEq (coeff M x).B.toLinearMap inj dim
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

theorem Adapted.inverse_vertical (h : Adapted M x) {w : Dual} (hw : ∀ i, w (hor i) = 0) :
    (M (hor x)).inverse w = ver ((coeff M x).B.inverse (w.comp ver)) := by
  apply h.invertible.inverse_apply_eq.mpr
  have right := h.B_invertible.inverse_apply_eq.mp
    (rfl : (coeff M x).B.inverse (w.comp ver) = _)
  apply ContinuousLinearMap.ext
  intro u
  rw [h.on_ver, ← right]
  have hu := congrArg w (split_space u)
  simpa only [map_add, hw, zero_add, ContinuousLinearMap.comp_apply] using hu.symm

end Hopf.Ambient.Normal
