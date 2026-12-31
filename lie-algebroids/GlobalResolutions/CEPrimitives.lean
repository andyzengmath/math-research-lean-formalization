module

public import GlobalResolutions.CEFoldArity

@[expose] public section

/-!
# All primitives of the real suspension
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

/-- Primitive elements include every finite sum of suspended letters of different weights. -/
theorem coproduct_linearPart (y : ⨁ i, G i) :
    coproduct G (linearPart ℝ G y) =
      linearPart ℝ G y ⊗ₜ[ℝ] (1 : Split ℝ G) +
        (1 : Split ℝ G) ⊗ₜ[ℝ] linearPart ℝ G y := by
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add]
  | of i x => rw [linearPart_of, coproduct_symbol]
  | add u v hu hv =>
    rw [map_add, map_add, hu, hv, TensorProduct.add_tmul, TensorProduct.tmul_add]
    exact add_add_add_comm _ _ _ _

/-- A primitive has no terms of arity different from one. -/
theorem coproduct_primitive_iff (z : Split ℝ G) :
    coproduct G z = z ⊗ₜ[ℝ] (1 : Split ℝ G) + (1 : Split ℝ G) ⊗ₜ[ℝ] z ↔
      ∃! y : (⨁ i, G i), linearPart ℝ G y = z := by
  constructor
  · intro h
    rw [← arityProjection_one_eq_iff_existsUnique_linearPart, ← mul_coproduct_iff_arityProjection]
    rw [h, map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, one_mul, mul_one, pow_one,
      two_smul]
  · rintro ⟨y, rfl, _⟩
    exact coproduct_linearPart G y

theorem primitive_eq_of_projection_eq {x y : Split ℝ G}
    (hx : coproduct G x = x ⊗ₜ[ℝ] (1 : Split ℝ G) + (1 : Split ℝ G) ⊗ₜ[ℝ] x)
    (hy : coproduct G y = y ⊗ₜ[ℝ] (1 : Split ℝ G) + (1 : Split ℝ G) ⊗ₜ[ℝ] y)
    (h : cogeneratorProjection ℝ G x = cogeneratorProjection ℝ G y) : x = y := by
  obtain ⟨u, rfl, _⟩ := (coproduct_primitive_iff G x).mp hx
  obtain ⟨v, rfl, _⟩ := (coproduct_primitive_iff G y).mp hy
  rw [cogeneratorProjection_linearPart, cogeneratorProjection_linearPart] at h
  exact congrArg (linearPart ℝ G) h

end GlobalResolutions.Kernel.CE
