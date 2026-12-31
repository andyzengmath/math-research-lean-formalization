module

public import GlobalResolutions.CEInputContraction

@[expose] public section

/-!
# Normalized pairing on the two graded symmetric algebras

Act by the input and take the constant term. Evaluation on the empty
word is the augmentation. A single suspension tests a linear symbol
with the sign in Section 2.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

def pairing : Split A (duals A G) →ₗ[A] Split A G →ₗ[A] A :=
  (LinearMap.mk₂ A (fun c f => constantTerm A (duals A G) (inputAction A G c f))
    (by
      intros
      rw [map_add, LinearMap.add_apply, map_add])
    (by
      intros
      rw [map_smul, LinearMap.smul_apply, map_smul])
    (by
      intros
      rw [map_add, map_add])
    (by
      intros
      rw [map_smul, map_smul])).flip

theorem pairing_apply (f : Split A (duals A G)) (c : Split A G) :
    pairing A G f c = constantTerm A (duals A G) (inputAction A G c f) := rfl

theorem pairing_one (f : Split A (duals A G)) :
    pairing A G f 1 = constantTerm A (duals A G) f := by
  rw [pairing_apply, map_one, one_apply_eq_self]

theorem pairing_coeff (f : Split A (duals A G)) (a : A) :
    pairing A G f (algebraMap A (Split A G) a) = a * constantTerm A (duals A G) f := by
  rw [pairing_apply, AlgHom.commutes, Module.algebraMap_end_apply, map_smul, smul_eq_mul]

theorem pairing_last (i) (x : G i) (f : Split A (duals A G)) (c : Split A G) :
    pairing A G f (c * symbol A G i x) = pairing A G (insertInput A G i x f) c := by
  rw [pairing_apply, map_mul, mul_apply_eq_comp, inputAction_symbol, pairing_apply]

theorem pairing_symbol (i) (l : duals A G i) (x : G i) :
    pairing A G (symbol A (duals A G) i l) (symbol A G i x) = normSign i • l x := by
  rw [pairing_apply, inputAction_symbol, insertInput_apply, contract_symbol,
    AlgHom.commutes, suspendedEval_apply]
  rfl

theorem pairing_symbol_ne {i j} (h : i ≠ j) (l : duals A G i) (x : G j) :
    pairing A G (symbol A (duals A G) i l) (symbol A G j x) = 0 := by
  rw [pairing_apply, inputAction_symbol, insertInput_apply,
    contract_symbol_ne A _ j _ h.symm, map_zero]

theorem pairing_unsigned (i) (l : duals A G i) (x : G i) :
    pairing A G (unsigned A G i l) (symbol A G i x) = l x := by
  rw [unsigned, LinearMap.comp_apply, pairing_symbol, xi_apply, smul_smul, normSign_sq,
    one_smul]

end GlobalResolutions.Kernel.CE
