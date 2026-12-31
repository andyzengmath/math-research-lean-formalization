module

public import GlobalResolutions.CEJetSign
public import GlobalResolutions.CEValues
public import GlobalResolutions.CECentralizer

@[expose] public section

/-!
# Values of a degree-one derivation on the coefficients and symbols

The symbol rule is additive in the label. For a variable coefficient a,
the balance law includes the product of its derivative with the symbol.
-/

open GlobalResolutions.Kernel.Balanced

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] [Algebra ℝ A] (E : ℕ → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]

structure Rules where
  base : A →ₗ[ℝ] Split A E
  letterD : ∀ i, E i →+ Split A E
  base_degree : ∀ a, base a ∈ (grading A E).grade.part 1
  letter_degree : ∀ i x, letterD i x ∈ (grading A E).grade.part (degree i + 1)
  product : ∀ a b, base (a * b) =
    base a * algebraMap A (Split A E) b + algebraMap A (Split A E) a * base b
  balance : ∀ i (a : A) x, letterD i (a • x) =
    base a * symbol A E i x + algebraMap A (Split A E) a * letterD i x

namespace Rules

variable {A E} (r : Rules A E)

theorem base_one : r.base 1 = 0 := by
  have h := r.product 1 1
  rw [one_mul, map_one (algebraMap A (Split A E)), mul_one, one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

def jetBase : A →ₐ[ℝ] Matrix (Fin 2) (Fin 2) (Split A E) := by
  let b := (inclusion A E).hom.toLinearMap
  refine AlgHom.ofLinearMap ((jet (grading A E)).comp (b.prod r.base)) ?_ ?_
  · change jet (grading A E) (algebraMap A (Split A E) 1, r.base 1) = 1
    rw [map_one, base_one, jet_one]
  · intro a c
    change jet (grading A E) (algebraMap A (Split A E) (a * c), r.base (a * c)) =
      jet (grading A E) (algebraMap A (Split A E) a, r.base a) *
      jet (grading A E) (algebraMap A (Split A E) c, r.base c)
    rw [jet_mul, (grading A E).grade.parity_of_mem (coeff_mem A E a), koszul_zero,
      one_smul, map_mul, product]

def jetSymbol (i) : E i →+ Matrix (Fin 2) (Fin 2) (Split A E) :=
  (jet (grading A E)).toAddMonoidHom.comp
    ((symbol A E i).toAddMonoidHom.prod (r.letterD i))

theorem jetBase_apply (a : A) :
    r.jetBase a = jet (grading A E) (algebraMap A (Split A E) a, r.base a) := rfl

theorem jetSymbol_apply (i) (x : E i) :
    r.jetSymbol i x = jet (grading A E) (symbol A E i x, r.letterD i x) := rfl

end Rules

end GlobalResolutions.Kernel.CE
