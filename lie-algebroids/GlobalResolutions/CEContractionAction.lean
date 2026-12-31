module

public import GlobalResolutions.CEGradedComm
public import GlobalResolutions.CEGenerators

@[expose] public section

/-!
# Contraction on the split Chevalley–Eilenberg algebra

Left multiplication on a value and its derivative realizes the signed
product rule. The signed relations hold on these pairs over any commutative
coefficient ring.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (E : ℕ → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]

namespace Contraction

variable (i : ℕ) (l : E i →ₗ[A] A)

/-- A functional on one slot, evaluated as zero on every other slot. -/
def atSlot (i j : ℕ) : (E i →ₗ[A] A) →ₗ[A] E j →ₗ[A] A :=
  (LinearMap.proj j).comp (LinearMap.single A (fun k => E k →ₗ[A] A) i)

theorem atSlot_same : atSlot A E i i l = l := by
  rw [atSlot, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply, Pi.single_eq_same]

theorem atSlot_ne {j : ℕ} (h : i ≠ j) : atSlot A E i j l = 0 := by
  rw [atSlot, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
    Pi.single_eq_of_ne h.symm]

/-- A sign involving the evaluation slot may use the degree of either index. -/
theorem atSlot_sign (j : ℕ) (x : E j) (d : ℤ) (y : Split A E) :
    koszul (degree i * d) • (atSlot A E i j l x • y) =
    koszul (degree j * d) • (atSlot A E i j l x • y) := by
  by_cases h : i = j
  · subst j
    rfl
  · rw [atSlot_ne A E i l h, LinearMap.zero_apply, zero_smul]
    simp only [zsmul_eq_mul, mul_zero]

/-- The two orders of applying the product rule have three terms to match. -/
theorem interchange {M : Type*} [AddCommGroup M] {d s t : ℤ} {p q u v : M}
    (hp : t • p = koszul d • p) (hq : s • q = koszul d • q)
    (hu : u = koszul d • v) :
    p + s • (q + t • u) = koszul d • (q + t • (p + s • v)) := by
  rw [zsmul_add, zsmul_add _ _ t, zsmul_add _ _ (koszul d), zsmul_add _ _ (koszul d),
    hp, hq, smul_smul (koszul d) (koszul d), koszul_sq, one_smul, hu, add_left_comm]
  rw [smul_comm t (koszul d), smul_comm s (koszul d), smul_comm s t]

/-- A letter acts by left multiplication on the value and the product rule on
the derivative. -/
def action (j : ℕ) :
    E j →ₗ[A] Module.End A (Split A E × Split A E) :=
  LinearMap.mk₂ A (fun x z =>
    (symbol A E j x * z.1,
      atSlot A E i j l x • z.1 + koszul (degree i * degree j) • (symbol A E j x * z.2)))
    (by
      intro x y z
      rw [map_add, map_add, add_mul, add_smul, add_mul, zsmul_add, add_add_add_comm,
        Prod.mk_add_mk])
    (by
      intro a x z
      rw [map_smul, map_smul, smul_mul_assoc, smul_mul_assoc, smul_assoc,
        smul_comm (koszul _) a, Prod.smul_mk, smul_add])
    (by
      intro x z w
      rw [Prod.fst_add, Prod.snd_add, mul_add, smul_add, mul_add, zsmul_add,
        add_add_add_comm, Prod.mk_add_mk])
    (by
      intro a x z
      rw [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, mul_smul_comm,
        smul_comm (atSlot A E i j l x) a, smul_comm (koszul _) a, Prod.smul_mk, smul_add])

private theorem action_apply (j) (x : E j) (z) :
    action A E i l j x z =
      (symbol A E j x * z.1,
        atSlot A E i j l x • z.1 + koszul (degree i * degree j) • (symbol A E j x * z.2)) :=
  rfl

theorem action_signed :
    Signed A E (T := Module.End A (Split A E × Split A E)) (action A E i l) := by
  intro j k x y
  apply LinearMap.ext
  intro z
  change action A E i l j x (action A E i l k y z) =
    koszul (degree j * degree k) • action A E i l k y (action A E i l j x z)
  rw [action_apply, action_apply, action_apply, action_apply, Prod.smul_mk]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [← mul_assoc, symbol_mul, smul_mul_assoc, mul_assoc]
  · dsimp only
    simp only [mul_add, mul_smul_comm]
    apply interchange
    · exact atSlot_sign A E i l j x (degree k) _
    · rw [mul_comm (degree j) (degree k)]
      exact atSlot_sign A E i l k y (degree j) _
    · rw [← mul_assoc, symbol_mul, smul_mul_assoc, mul_assoc]

/-- The action descends through linearity and signed interchange of the letters. -/
def representation : Split A E →ₐ[A] Module.End A (Split A E × Split A E) :=
  lift A E (T := Module.End A (Split A E × Split A E))
    (action A E i l) (action_signed A E i l)

private theorem representation_symbol (j) (x : E j) :
    representation A E i l (symbol A E j x) = action A E i l j x := by
  rw [representation, lift_symbol]

private theorem representation_fst (x : Split A E) (z : Split A E × Split A E) :
    (representation A E i l x z).1 = x * z.1 := by
  induction x using induction A E generalizing z with
  | coeff a =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply, Prod.smul_fst, Algebra.smul_def]
  | gen j x => rw [representation_symbol, action_apply]
  | add _ _ hx hy => rw [map_add, LinearMap.add_apply, Prod.fst_add, hx, hy, add_mul]
  | mul _ _ hx hy => rw [map_mul, mul_apply_eq_comp, hx, hy, mul_assoc]

/-- Evaluate the action on the value and derivative of the unit, then read the derivative. -/
def derivative : Module.End A (Split A E) :=
  (LinearMap.snd A _ _).comp
    ((LinearMap.applyₗ ((1, 0) : Split A E × Split A E)).comp
      (representation A E i l).toLinearMap)

theorem derivative_coeff (a : A) :
    derivative A E i l (algebraMap A (Split A E) a) = 0 := by
  change (representation A E i l (algebraMap A (Split A E) a) (1, 0)).2 = _
  rw [AlgHom.commutes, Module.algebraMap_end_apply, Prod.smul_snd, smul_zero]

theorem derivative_symbol_mul (j) (x : E j) (y : Split A E) :
    derivative A E i l (symbol A E j x * y) =
      atSlot A E i j l x • y +
        koszul (degree i * degree j) • (symbol A E j x * derivative A E i l y) := by
  change (representation A E i l (symbol A E j x * y) (1, 0)).2 = _
  rw [map_mul, mul_apply_eq_comp, representation_symbol, action_apply]
  dsimp only
  rw [representation_fst, mul_one]
  rfl

end Contraction

end GlobalResolutions.Kernel.CE
