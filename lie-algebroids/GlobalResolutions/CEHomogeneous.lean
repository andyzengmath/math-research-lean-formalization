module

public import GlobalResolutions.CEUniversal
public import GlobalResolutions.BalancedModule

@[expose] public section

/-!
# Homogeneous expressions

We retain the proofs of degree for products, including products that vanish
in the quotient. Zero belongs to every part. Real scalar closure follows
from multiplication by the corresponding coefficient.
-/

open GlobalResolutions.Kernel.Balanced

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (E : ℕ → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]

inductive Homogeneous : ℤ → Split A E → Prop
  | zero (d) : Homogeneous d 0
  | coeff (a : A) : Homogeneous 0 (algebraMap A (Split A E) a)
  | gen (i) (x : E i) : Homogeneous (degree i) (symbol A E i x)
  | add {d x y} : Homogeneous d x → Homogeneous d y → Homogeneous d (x + y)
  | mul {d k x y} : Homogeneous d x → Homogeneous k y → Homogeneous (d + k) (x * y)

variable [Algebra ℝ A]

def part (d : ℤ) : Submodule ℝ (Split A E) where
  carrier := {x | Homogeneous A E d x}
  zero_mem' := .zero d
  add_mem' := .add
  smul_mem' r x hx := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℝ A (Split A E)]
    have h := Homogeneous.mul (Homogeneous.coeff (A := A) (E := E) (algebraMap ℝ A r)) hx
    rw [zero_add] at h
    exact h

theorem mem_part {d : ℤ} {x : Split A E} :
    x ∈ part A E d ↔ Homogeneous A E d x := Iff.rfl

/-- Multiplication distributes over sums of terms of possibly different degrees. -/
theorem mul_mem_sum (x y : Split A E)
    (hx : x ∈ ⨆ d, part A E d) (hy : y ∈ ⨆ d, part A E d) :
    x * y ∈ ⨆ d, part A E d := by
  refine Submodule.iSup_induction (part A E) (motive := fun u => u * y ∈ ⨆ d, part A E d)
    hx ?_ (by simp) ?_
  · intro i u hu
    refine Submodule.iSup_induction (part A E) (motive := fun v => u * v ∈ ⨆ d, part A E d)
      hy ?_ (by simp) ?_
    · intro j v hv
      exact Submodule.mem_iSup_of_mem (i + j) ((mem_part A E).mpr
        (.mul ((mem_part A E).mp hu) ((mem_part A E).mp hv)))
    · intro v w hv hw
      rw [mul_add]
      exact add_mem hv hw
  · intro u v hu hv
    rw [add_mul]
    exact add_mem hu hv

theorem cover : (⨆ d, part A E d) = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro z
  induction z using induction A E with
  | coeff a => exact Submodule.mem_iSup_of_mem 0 ((mem_part A E).mpr (.coeff a))
  | gen i x => exact Submodule.mem_iSup_of_mem (degree i) ((mem_part A E).mpr (.gen i x))
  | mul x y hx hy => exact mul_mem_sum A E x y hx hy
  | add x y hx hy => exact add_mem hx hy

end GlobalResolutions.Kernel.CE
