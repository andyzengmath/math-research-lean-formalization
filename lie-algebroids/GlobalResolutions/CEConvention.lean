module

public import GlobalResolutions.CEFunctionPart
public import GlobalResolutions.CENormalization

@[expose] public section

/-!
# Normalized and unsigned CE symbols

The generator indexed by a functional is the normalized generator of
Section 2. The signed involution converts the entire presentation to
unsigned labels, including nontrivial signs in slots one and two.
-/

open GlobalResolutions.Kernel.Balanced

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] [Algebra ℝ A] (E : ℕ → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]

def signValues : Values E (inclusion A E) where
  value i := normSign i • (symbol A E i).toAddMonoidHom
  coeff := by
    intro i a x
    change normSign i • symbol A E i (a • x) = _
    rw [map_smul, Algebra.smul_def, inclusion_apply, ← mul_smul_comm]
    rfl
  degree_mem i x := ((grading A E).grade.part (degree i)).toAddSubgroup.zsmul_mem
    (symbol_mem A E i x) (normSign i)

def rephase : ScalarMap (grading A E) (grading A E) :=
  (signValues A E).extend (gradedComm A E)

theorem rephase_coeff (a : A) :
    (rephase A E).hom (algebraMap A (Split A E) a) = algebraMap A (Split A E) a :=
  (signValues A E).extend_coeff _ a

theorem rephase_symbol (i) (x : E i) :
    (rephase A E).hom (symbol A E i x) = normSign i • symbol A E i x :=
  (signValues A E).extend_symbol _ i x

theorem rephase_involutive : Function.Involutive (rephase A E).hom := by
  intro z
  induction z using induction A E with
  | coeff a => rw [rephase_coeff, rephase_coeff]
  | gen i x => rw [rephase_symbol, map_zsmul, rephase_symbol, smul_smul, normSign_sq, one_smul]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul _ _ hx hy => rw [map_mul, map_mul, hx, hy]

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

abbrev duals (i : ℕ) := G i →ₗ[A] A

def unsigned (i : ℕ) : duals A G i →ₗ[A] Split A (duals A G) :=
  (symbol A (duals A G) i).comp (xi i)

omit [Algebra ℝ A] in
theorem unsigned_xi (i : ℕ) (l : duals A G i) :
    unsigned A G i (xi i l) = symbol A (duals A G) i l := by
  rw [unsigned, LinearMap.comp_apply, xi_involutive]

theorem rephase_dual (i : ℕ) (l : duals A G i) :
    (rephase A (duals A G)).hom (symbol A (duals A G) i l) = unsigned A G i l := by
  rw [rephase_symbol, unsigned, LinearMap.comp_apply]
  change _ = symbol A (duals A G) i (normSign i • l)
  rw [map_zsmul]

end GlobalResolutions.Kernel.CE
