module

public import GlobalResolutions.CEPairingWeight
public import GlobalResolutions.CEWordBounds

@[expose] public section

/-!
# The normalized pairing in each arity

Contraction removes one letter, so only equal arities pair.
Two symbols of degree one illustrate the tensor sign.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

theorem pairing_scalar (a : A) (c : Split A G) :
    pairing A G (algebraMap A (Split A (duals A G)) a) c = a * constantTerm A G c := by
  rw [← mul_one (algebraMap A (Split A (duals A G)) a), ← Algebra.smul_def, map_smul,
    LinearMap.smul_apply, pairing_unit, smul_eq_mul]

theorem pairing_symbol_empty (i) (l : duals A G i) :
    pairing A G (symbol A (duals A G) i l) 1 = 0 := by
  rw [pairing_one, constantTerm_symbol]

private theorem contract_arity (i : ℕ) (l : G i →ₗ[A] A) (v : List (Σ j, G j))
    (L : Split A G →ₗ[A] A)
    (hL : ∀ u : List (Σ j, G j), u.length + 1 = v.length → L (wordValue A u) = 0) :
    L (contract A G i l (wordValue A v)) = 0 := by
  induction v generalizing L with
  | nil =>
    have h : contract A G i l 1 = 0 := Contraction.derivative_one A G i l
    rw [wordValue_nil, h, map_zero]
  | cons y v ih =>
    obtain ⟨j, y⟩ := y
    have tail : L (symbol A G j y * contract A G i l (wordValue A v)) = 0 := by
      refine ih (L.comp (LinearMap.mulLeft A (symbol A G j y))) ?_
      intro u hu
      rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← wordValue_cons]
      exact hL _ (congrArg Nat.succ hu)
    rw [wordValue_cons, contract_symbol_mul, map_add, map_smul, map_zsmul,
      hL v rfl, tail, smul_zero, smul_zero, add_zero]

/-- The pairing vanishes across distinct word lengths, even at equal weight. -/
theorem pairing_arity_ne (v : List (Σ i, duals A G i)) (w : List (Σ i, G i))
    (h : v.length ≠ w.length) : pairing A G (wordValue A v) (wordValue A w) = 0 := by
  induction w using List.reverseRecOn generalizing v with
  | nil =>
    cases v with
    | nil => exact (h rfl).elim
    | cons y v =>
      obtain ⟨j, y⟩ := y
      rw [wordValue_nil, pairing_one, wordValue_cons, map_mul, constantTerm_symbol, zero_mul]
  | append_singleton w x ih =>
    obtain ⟨i, x⟩ := x
    rw [wordValue_append, wordValue_cons, wordValue_nil, mul_one, pairing_last, insertInput_apply]
    refine contract_arity A (duals A G) i (suspendedEval A G i x) v
      ((pairing A G).flip (wordValue A w)) ?_
    intro u hu
    apply ih u
    intro he
    apply h
    rw [List.length_append, List.length_singleton, ← hu, he]

theorem pairing_symbol_arity (i) (l : duals A G i) (w : List (Σ j, G j))
    (hw : w.length ≠ 1) :
    pairing A G (symbol A (duals A G) i l) (wordValue A w) = 0 := by
  simpa only [wordValue_cons, wordValue_nil, mul_one] using
    pairing_arity_ne A G [⟨i, l⟩] w hw.symm

theorem pairing_length {d : ℤ} {f : Split A (duals A G)} (hf : Homogeneous A (duals A G) d f)
    (w : List (Σ i, G i)) (h : d < w.length) : pairing A G f (wordValue A w) = 0 :=
  pairing_orthogonal A G hf (wordValue_homogeneous A w) (h.trans_le (inputWeight_ge_length w)).ne

/-- Section 2's product of two degree-one generators is the negative
of the unsigned alternating evaluation. -/
theorem pairing_degree_one (l m : duals A G 0) (x y : G 0) :
    pairing A G (symbol A (duals A G) 0 l * symbol A (duals A G) 0 m)
        (symbol A G 0 x * symbol A G 0 y) = l y * m x - l x * m y := by
  have h := Homogeneous.gen (A := A) (E := duals A G) 0 l
  rw [pairing_last, insertInput_mul A G 0 y h, insertInput_apply, insertInput_apply,
    contract_symbol, contract_symbol, suspendedEval_apply, suspendedEval_apply,
    normSign_zero, one_smul, one_smul, show koszul (degree 0 * degree 0) = -1 from rfl,
    neg_smul, one_smul, ← Algebra.smul_def, ← Algebra.commutes, ← Algebra.smul_def]
  rw [map_add, LinearMap.add_apply, map_neg, LinearMap.neg_apply, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, pairing_symbol, pairing_symbol,
    normSign_zero, one_smul, one_smul, smul_eq_mul, smul_eq_mul, sub_eq_add_neg,
    mul_comm (m y) (l x)]

end GlobalResolutions.Kernel.CE
