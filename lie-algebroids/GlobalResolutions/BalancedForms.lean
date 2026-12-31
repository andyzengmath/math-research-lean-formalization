module

public import GlobalResolutions.BalancedIteration
public import GlobalResolutions.BalancedBraid

@[expose] public section

/-!
# Identification with forms written first

Here A is the ring of base scalars, B the source and C the target. The target
acts on the first factor of its ordinary tensor with the coefficients.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.Balanced

variable {A B C M : Type*} [CommRing A] [Algebra ℝ A]
  [Ring B] [Algebra ℝ B] [Ring C] [Algebra ℝ C] [Algebra A C] [IsScalarTower ℝ A C]
  [AddCommGroup M] [Module ℝ M] [Module A M] [IsScalarTower ℝ A M]
  {α : RingGrade A} {β : RingGrade B} {γ : RingGrade C}
  (V : Right α M) (f : ScalarMap α β) (g : ScalarMap β γ)
  (h0 : α.DegreeZero) (hV : ∀ x a, V.act x a = a • x)
  (hc : ∀ a c, (g.comp f).hom a * c = a • c)

def formsFirst : Extension (extend V f) g ≃ₗ[ℝ] C ⊗[A] M :=
  (flatten V f g).trans (braid V (g.comp f) h0 hV hc)

theorem formsFirst_gen {i j k : ℤ} {x : M} {b : B} {c : C}
    (hx : x ∈ V.grade.part i) (hb : b ∈ β.grade.part j) (hc' : c ∈ γ.grade.part k) :
    formsFirst V f g h0 hV hc (gen (extend V f) g (gen V f x b) c) =
      koszul (i * (j + k)) • ((g.hom b * c) ⊗ₜ[A] x) := by
  rw [formsFirst, LinearEquiv.trans_apply, flatten_gen,
    braid_gen V (g.comp f) h0 hV hc hx (γ.mul_mem (g.preserves hb) hc')]

theorem formsFirst_symm_tmul {i j : ℤ} {x : M} {c : C}
    (hx : x ∈ V.grade.part i) (hc' : c ∈ γ.grade.part j) :
    (formsFirst V f g h0 hV hc).symm (c ⊗ₜ[A] x) =
      koszul (i * j) • gen (extend V f) g (gen V f x 1) c := by
  rw [formsFirst, LinearEquiv.symm_trans_apply,
    braid_symm_tmul V (g.comp f) h0 hV hc hx hc', map_zsmul, flatten_symm_gen]

theorem formsFirst_degree {i j : ℤ} {x : M} {c : C}
    (hx : x ∈ V.grade.part i) (hc' : c ∈ γ.grade.part j) :
    c ⊗ₜ[A] x ∈ ((totalGrade (extend V f) g).transfer
      (formsFirst V f g h0 hV hc)).part (j + i) := by
  have hu := gen_mem V f hx β.one_mem
  rw [add_zero] at hu
  rw [Grading.mem_transfer, formsFirst_symm_tmul V f g h0 hV hc hx hc', add_comm]
  exact Submodule.smul_of_tower_mem _ _ (gen_mem (extend V f) g hu hc')

theorem formsFirst_interchanges (hγ : γ.GradedComm) :
    Interchanges (extend (extend V f) g) (formsFirst V f g h0 hV hc) := by
  intro i j z c hz hc'
  rw [formsFirst, LinearEquiv.trans_apply, flatten_act, LinearEquiv.trans_apply]
  exact braid_interchanges V (g.comp f) h0 hV hc hγ (flatten_grade V f g hz) hc'

end GlobalResolutions.Kernel.Balanced
