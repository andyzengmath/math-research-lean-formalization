module

public import GlobalResolutions.CELowDegrees
public import GlobalResolutions.CEDerivations

@[expose] public section

/-!
# The coefficient differential as a map to the first generator module

A degree-one differential sends a coefficient to a unique symbol from
slot zero. The product rule for coefficients is an ordinary derivation
rule with values in this module.
-/

open GlobalResolutions.Kernel.Balanced

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A : Type*} [CommRing A] [Algebra ℝ A] {E : ℕ → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]

variable (D : Differential (grading A E))

theorem functionPart_exists (a : A) :
    ∃! x, symbol A E 0 x = D.toLinearMap (algebraMap A (Split A E) a) :=
  degree_one.mp (D.degree (coeff_mem A E a))

def functionPart (a : A) : E 0 :=
  (functionPart_exists D a).exists.choose

theorem functionPart_spec (a : A) :
    symbol A E 0 (functionPart D a) = D.toLinearMap (algebraMap A (Split A E) a) ∧
    ∀ x, symbol A E 0 x = D.toLinearMap (algebraMap A (Split A E) a) → x = functionPart D a := by
  have h := (functionPart_exists D a).exists.choose_spec
  exact ⟨h, fun _ hx => (functionPart_exists D a).unique hx h⟩

theorem symbol_functionPart (a : A) :
    symbol A E 0 (functionPart D a) = D.toLinearMap (algebraMap A (Split A E) a) :=
  (functionPart_spec D a).1

theorem functionPart_add (a b : A) :
    functionPart D (a + b) = functionPart D a + functionPart D b := by
  apply symbol_injective A E 0
  rw [symbol_functionPart, map_add, map_add, map_add, symbol_functionPart, symbol_functionPart]

theorem functionPart_mul (a b : A) :
    functionPart D (a * b) = b • functionPart D a + a • functionPart D b := by
  apply symbol_injective A E 0
  rw [symbol_functionPart, map_mul, D.leibniz (coeff_mem A E a), koszul_zero,
    one_smul, map_add, map_smul, map_smul, symbol_functionPart, symbol_functionPart,
    Algebra.smul_def, Algebra.smul_def, Algebra.commutes b]

variable {T : Type*} [Ring T] [Algebra ℝ T] {β : RingGrade T}
    {f : ScalarMap (RingGrade.base A) β}

/-- The coefficient equation uses only the prescribed value in slot zero. -/
theorem Values.commutes_iff_functionPart (v : Values E f) (hc : β.GradedComm)
    (e : Differential β) :
    (v.extend hc).Commutes D e ↔
      (∀ a, e.toLinearMap (f.hom a) = v.value 0 (functionPart D a)) ∧
      (∀ i x, (v.extend hc).hom (D.toLinearMap (symbol A E i x)) =
        e.toLinearMap (v.value i x)) := by
  rw [v.commutes_iff]
  refine and_congr_left' (forall_congr' fun a => ?_)
  rw [← symbol_functionPart D a, v.extend_symbol, eq_comm]

end GlobalResolutions.Kernel.CE
