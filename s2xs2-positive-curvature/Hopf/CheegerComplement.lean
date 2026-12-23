import Hopf.Lift

namespace Hopf.Ambient.Cheeger.Parametric

/-- Complete a surjective linear derivative to coordinates fixing its kernel. -/
theorem complete_derivative {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (D : X →L[ℝ] Y) (hs : Function.Surjective D)
    (K : Submodule ℝ X) (hk : LinearMap.ker D.toLinearMap = K) :
    ∃ V : X ≃L[ℝ] Y × K, (∀ x, (V x).1 = D x) ∧ ∀ v : K, V v.val = (0, v) := by
  obtain ⟨R, hR⟩ :=
    D.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have rightInv (y : Y) : D (R y) = y := LinearMap.congr_fun hR y
  have van (v : K) : D v = 0 := by
    apply (LinearMap.mem_ker (f := D.toLinearMap)).mp
    rw [hk]
    exact v.property
  let P : X →ₗ[ℝ] K := (LinearMap.id - R.comp D.toLinearMap).codRestrict K fun x ↦ by
    rw [← hk]
    change D (x - R (D x)) = 0
    rw [map_sub, rightInv, sub_self]
  let V : X ≃ₗ[ℝ] Y × K :=
    { toLinearMap := D.toLinearMap.prod P
      invFun := fun p ↦ R p.1 + p.2.val
      left_inv := fun x ↦ by
        change R (D x) + (x - R (D x)) = x
        abel
      right_inv := fun ⟨y, v⟩ ↦ by
        have h : D (R y + v.val) = y := by rw [map_add, rightInv, van, add_zero]
        apply Prod.ext h
        apply Subtype.ext
        change R y + v.val - R (D (R y + v.val)) = v.val
        rw [h]
        abel }
  refine ⟨V.toContinuousLinearEquiv, fun _ ↦ rfl, fun v ↦ Prod.ext (van v) ?_⟩
  apply Subtype.ext
  change v.val - R (D v.val) = v.val
  rw [van, map_zero, sub_zero]

end Hopf.Ambient.Cheeger.Parametric
