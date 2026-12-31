module

public import GlobalResolutions.CEPairing

@[expose] public section

/-!
# The pairing vanishes across different weights
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

theorem Homogeneous.constantTerm_eq_zero {d : ℤ} {x : Split A G}
    (hx : Homogeneous A G d x) (hd : d ≠ 0) : constantTerm A G x = 0 := by
  induction hx with
  | zero => rw [map_zero]
  | coeff => exact (hd rfl).elim
  | gen => exact constantTerm_symbol _ _ _ _
  | add _ _ hu hv => rw [map_add, hu hd, hv hd, zero_add]
  | @mul i j x y _ _ hu hv =>
    rw [map_mul]
    by_cases h : i = 0
    · rw [hv (by omega), mul_zero]
    · rw [hu h, zero_mul]

theorem inputAction_degree {p q : ℤ} {f : Split A (duals A G)} {c : Split A G}
    (hf : Homogeneous A (duals A G) p f) (hc : Homogeneous A G q c) :
    Homogeneous A (duals A G) (p - q) (inputAction A G c f) := by
  induction hc generalizing p f with
  | zero =>
    rw [map_zero, LinearMap.zero_apply]
    exact .zero _
  | coeff a =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply, sub_zero]
    exact hf.smul a
  | gen i x =>
    rw [inputAction_symbol]
    exact insertInput_degree A G i x hf
  | add _ _ hu hv =>
    rw [map_add, LinearMap.add_apply]
    exact (hu hf).add (hv hf)
  | @mul i j x y _ _ hu hv =>
    rw [map_mul, mul_apply_eq_comp, add_comm i j, ← sub_sub]
    exact hu (hv hf)

theorem pairing_orthogonal {p q : ℤ} {f : Split A (duals A G)} {c : Split A G}
    (hf : Homogeneous A (duals A G) p f) (hc : Homogeneous A G q c) (h : p ≠ q) :
    pairing A G f c = 0 := by
  rw [pairing_apply]
  exact Homogeneous.constantTerm_eq_zero A _ (inputAction_degree A G hf hc) (sub_ne_zero.mpr h)

theorem inputAction_one (c : Split A G) :
    inputAction A G c 1 =
      algebraMap A (Split A (duals A G)) (constantTerm A G c) := by
  induction c using cons_induction A G with
  | one => rw [map_one (inputAction A G), one_apply_eq_self, map_one, map_one]
  | smul a c h =>
    rw [map_smul, LinearMap.smul_apply, h, map_smul, smul_eq_mul, map_mul, Algebra.smul_def]
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, map_add, map_add]
  | gen_mul i x c h =>
    rw [map_mul, mul_apply_eq_comp, h, inputAction_symbol, insertInput_apply,
      contract_coeff, map_mul, constantTerm_symbol, zero_mul, map_zero]

theorem pairing_unit (c : Split A G) :
    pairing A G 1 c = constantTerm A G c := by
  rw [pairing_apply, inputAction_one, AlgHom.commutes]
  rfl

end GlobalResolutions.Kernel.CE
