module

public import GlobalResolutions.BalancedTwist
public import GlobalResolutions.BalancedOrdinary
public import GlobalResolutions.BalancedRight
public import GlobalResolutions.BalancedInterchange
public import Mathlib.LinearAlgebra.TensorProduct.Tower

@[expose] public section

/-!
# Signed interchange with the ordinary forms-first tensor product
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.Balanced

variable {A B M : Type*} [CommRing A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]
  [Algebra A B] [IsScalarTower ℝ A B]
  [AddCommGroup M] [Module ℝ M] [Module A M] [IsScalarTower ℝ A M]
  {α : RingGrade A} {β : RingGrade B} (V : Right α M) (f : ScalarMap α β)
  (h0 : α.DegreeZero) (hV : ∀ x a, V.act x a = a • x)
  (hf : ∀ a b, f.hom a * b = a • b)

/-- The left factor of the target has its usual left multiplication action. -/
def braid : Extension V f ≃ₗ[ℝ] B ⊗[A] M :=
  ((twist V f h0).trans (ordinary V f hV hf)).trans
    ((TensorProduct.comm A M B).restrictScalars ℝ)

theorem braid_gen {i j : ℤ} {x : M} {b : B} (hx : x ∈ V.grade.part i)
    (hb : b ∈ β.grade.part j) :
    braid V f h0 hV hf (gen V f x b) = koszul (i * j) • (b ⊗ₜ[A] x) := by
  rw [braid, LinearEquiv.trans_apply, LinearEquiv.trans_apply, twist_gen V f h0 hx hb,
    map_zsmul, ordinary_gen, map_zsmul]
  rfl

theorem braid_symm_tmul {i j : ℤ} {x : M} {b : B} (hx : x ∈ V.grade.part i)
    (hb : b ∈ β.grade.part j) :
    (braid V f h0 hV hf).symm (b ⊗ₜ[A] x) = koszul (i * j) • gen V f x b := by
  rw [LinearEquiv.symm_apply_eq, map_zsmul, braid_gen V f h0 hV hf hx hb,
    smul_smul, koszul_sq, one_smul]

theorem braid_interchanges (hc : β.GradedComm) :
    Interchanges (extend V f) (braid V f h0 hV hf) := by
  intro n j z b hz hb
  refine grade_induction V f hz ?_ ?_
  · intro k l x c hx hcl hkl
    rw [extend_act_gen, braid_gen V f h0 hV hf hx (β.mul_mem hcl hb),
      braid_gen V f h0 hV hf hx hcl, ← hkl, hc hcl hb, ← TensorProduct.smul_tmul',
      smul_comm b (koszul (k * l)), TensorProduct.smul_tmul' b c x, smul_eq_mul b c,
      smul_smul, smul_smul, mul_add, add_mul, koszul_add, koszul_add, mul_assoc,
      mul_comm (koszul (k * l))]
  · intro u v hu hv
    simp only [map_add, LinearMap.add_apply, hu, hv, smul_add]

end GlobalResolutions.Kernel.Balanced
