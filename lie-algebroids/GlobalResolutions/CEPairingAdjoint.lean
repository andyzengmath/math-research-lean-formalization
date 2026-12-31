module

public import GlobalResolutions.CEPairingWeight

@[expose] public section

/-!
# Right multiplication by a normalized symbol

The contraction on input chains is adjoint to right multiplication
on cochains. The two Leibniz signs agree on the only weights where
the paired term can contribute.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

variable (i : ℕ) (l : duals A G i)

private theorem last_contribution {p q : ℤ}
    {f : Split A (duals A G)} {c : Split A G}
    (hf : Homogeneous A (duals A G) p f) (hc : Homogeneous A G q c) (j) (x : G j) :
    koszul (degree j * p) • pairing A G
        (f * insertInput A G j x (symbol A (duals A G) i l)) c =
      koszul (degree i * q) • pairing A G f
        (c * contract A G i (xi i l) (symbol A G j x)) := by
  rw [insertInput_apply]
  by_cases h : i = j
  · subst j
    rw [contract_symbol, contract_symbol, suspendedEval_apply, xi_apply,
      ← Algebra.commutes, ← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def,
      map_smul, LinearMap.smul_apply, map_smul]
    by_cases hdeg : p = q
    · rw [hdeg]
    · rw [pairing_orthogonal A G hf hc hdeg, smul_zero, zsmul_zero, zsmul_zero]
  · rw [contract_symbol_ne A _ j _ (Ne.symm h), contract_symbol_ne A _ i _ h, mul_zero, mul_zero,
      map_zero, LinearMap.zero_apply, map_zero, zsmul_zero, zsmul_zero]

private theorem pairing_adjoint_hom {p q : ℤ}
    {f : Split A (duals A G)} {c : Split A G}
    (hf : Homogeneous A (duals A G) p f) (hc : Homogeneous A G q c) :
    pairing A G (f * symbol A (duals A G) i l) c =
      pairing A G f (contract A G i (xi i l) c) := by
  revert p f hf
  refine hc.snoc_induction (P := fun _ z => ∀ {p f}, Homogeneous A (duals A G) p f →
    pairing A G (f * symbol A (duals A G) i l) z =
      pairing A G f (contract A G i (xi i l) z)) ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _
    rw [map_zero, map_zero, map_zero]
  · intro p f _
    have h1 : contract A G i (xi i l) 1 = 0 := by
      simpa only [map_one] using contract_coeff A G i (xi i l) 1
    rw [pairing_one, map_mul, constantTerm_symbol, mul_zero, h1, map_zero]
  · intro a _ _ ih _ _ hf
    rw [map_smul, map_smul, map_smul, ih hf]
  · intro _ _ _ ih jh _ _ hf
    rw [map_add, map_add, map_add, ih hf, jh hf]
  · intro q z hz ih j x p f hf
    rw [pairing_last, insertInput_mul A G j x hf, map_add, LinearMap.add_apply,
      map_zsmul, LinearMap.smul_apply, contract_mul A G i _ hz, map_add,
      map_zsmul, pairing_last, ih (insertInput_degree A G j x hf)]
    exact congrArg (_ + ·) (last_contribution A G i l hf hz j x)

theorem pairing_adjoint [Algebra ℝ A] (f : Split A (duals A G)) (c : Split A G) :
    pairing A G (f * symbol A (duals A G) i l) c =
      pairing A G f (contract A G i (xi i l) c) := by
  induction c using (grading A G).grade.induction with
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
  | hom q c hc =>
    induction f using (grading A (duals A G)).grade.induction with
    | add x y hx hy =>
      rw [add_mul, map_add, LinearMap.add_apply, hx, hy, map_add, LinearMap.add_apply]
    | hom p f hf => exact pairing_adjoint_hom A G i l hf hc

theorem pairing_adjoint_unsigned [Algebra ℝ A] (f : Split A (duals A G)) (c : Split A G) :
    pairing A G (f * unsigned A G i l) c =
      pairing A G f (contract A G i l c) := by
  rw [unsigned, LinearMap.comp_apply, pairing_adjoint, xi_involutive]

theorem pairing_last_unsigned (x : G i) (f : Split A (duals A G)) (c : Split A G) :
    pairing A G f (c * symbol A G i (normSign i • x)) =
      pairing A G (contract A (duals A G) i (Module.Dual.eval A (G i) x) f) c := by
  have h : suspendedEval A G i (normSign i • x) = Module.Dual.eval A (G i) x := by
    apply LinearMap.ext
    intro k
    rw [suspendedEval_apply, map_zsmul, smul_smul, normSign_sq, one_smul]
    rfl
  rw [pairing_last, insertInput_apply, h]

end GlobalResolutions.Kernel.CE
