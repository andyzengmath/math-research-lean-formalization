module

public import GlobalResolutions.CEGradedComm
public import GlobalResolutions.BalancedBaseGrade

@[expose] public section

/-!
# Evaluation data for CE symbols

A graded map on coefficients and additive evaluations in each degree
determine the input. The coefficient rule uses that very map, so an
unrelated algebra structure on the target never enters the data.
-/

open GlobalResolutions.Kernel.Balanced

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] [Algebra ℝ A] (E : ℕ → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]

def inclusion : ScalarMap (RingGrade.base A) (grading A E) :=
  ScalarMap.fromBase (IsScalarTower.toAlgHom ℝ A (Split A E)) (coeff_mem A E)

theorem inclusion_apply (a : A) :
    (inclusion A E).hom a = algebraMap A (Split A E) a := rfl

variable {A}
variable {T : Type*} [Ring T] [Algebra ℝ T] {β : RingGrade T}

structure Values (f : ScalarMap (RingGrade.base A) β) where
  value : ∀ i, E i →+ T
  coeff : ∀ i (a : A) x, value i (a • x) = f.hom a * value i x
  degree_mem : ∀ i x, value i x ∈ β.grade.part (degree i)

variable {E} {f : ScalarMap (RingGrade.base A) β}

namespace Values

variable (v : Values E f) (hc : β.GradedComm)

/-- Transport the scalar action along the coefficient map. -/
def linear :
    let _ := f.algebra (RingGrade.base_zero A) hc
    ∀ i, E i →ₗ[A] T :=
  let _ := f.algebra (RingGrade.base_zero A) hc
  fun i => { v.value i with map_smul' := v.coeff i }

theorem signed :
    let _ := f.algebra (RingGrade.base_zero A) hc
    Signed A E (v.linear hc) :=
  fun i j x y => hc (v.degree_mem i x) (v.degree_mem j y)

def toHom : Split A E →ₐ[ℝ] T :=
  let _ := f.algebra (RingGrade.base_zero A) hc
  let _ := f.tower (RingGrade.base_zero A) hc
  (lift A E (v.linear hc) (v.signed hc)).restrictScalars ℝ

theorem toHom_coeff (a : A) :
    v.toHom hc (algebraMap A (Split A E) a) = f.hom a := by
  let _ := f.algebra (RingGrade.base_zero A) hc
  exact (lift A E (v.linear hc) (v.signed hc)).commutes a

theorem toHom_symbol (i) (x : E i) :
    v.toHom hc (symbol A E i x) = v.value i x := by
  let _ := f.algebra (RingGrade.base_zero A) hc
  exact lift_symbol A E (v.linear hc) (v.signed hc) i x

theorem preserves {d : ℤ} {x : Split A E} (h : Homogeneous A E d x) :
    v.toHom hc x ∈ β.grade.part d := by
  induction h with
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | coeff a =>
    rw [toHom_coeff]
    exact f.preserves (RingGrade.base_zero A a)
  | gen i x =>
    rw [toHom_symbol]
    exact v.degree_mem i x
  | add _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul _ _ hx hy =>
    rw [map_mul]
    exact β.mul_mem hx hy

end Values

end GlobalResolutions.Kernel.CE
