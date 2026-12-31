module

public import GlobalResolutions.BalancedRight

@[expose] public section

/-!
# Iterating scalar extension

The two successive balance relations combine by multiplication in the
last algebra. Inserting the middle unit gives the inverse.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.Balanced

variable {A B C M : Type*} [Ring A] [Ring B] [Ring C] [Algebra ℝ A] [Algebra ℝ B]
    [Algebra ℝ C] [AddCommGroup M] [Module ℝ M]
    {α : RingGrade A} {β : RingGrade B} {γ : RingGrade C}
    (V : Right α M) (f : ScalarMap α β) (g : ScalarMap β γ)

/-- Remove the intermediate scalar extension by multiplying in the target algebra. -/
def flatten : Extension (extend V f) g ≃ₗ[ℝ] Extension V (g.comp f) := by
  let changeScalar := lift V f ((gen V (g.comp f)).compl₂ g.hom.toLinearMap) (by
    intro x a b
    change gen V (g.comp f) (V.act x a) (g.hom b) =
      gen V (g.comp f) x (g.hom (f.hom a * b))
    rw [balance, map_mul g.hom]
    rfl)
  let combine := (extend V (g.comp f)).act.comp changeScalar
  have combine_gen (x : M) (b : B) (c : C) :
      combine (gen V f x b) c = gen V (g.comp f) x (g.hom b * c) :=
    extend_act_gen V (g.comp f) x (g.hom b) c
  let collapse := lift (extend V f) g combine (by
    intro u b c
    induction u using gen_induction V f with
    | one x y =>
      rw [extend_act_gen, combine_gen, combine_gen, map_mul g.hom, mul_assoc]
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv])
  let insert := lift V (g.comp f) ((gen (extend V f) g).comp ((gen V f).flip 1)) (by
    intro x a c
    change gen (extend V f) g (gen V f (V.act x a) 1) c =
      gen (extend V f) g (gen V f x 1) (g.hom (f.hom a) * c)
    rw [balance, mul_one, ← balance, extend_act_gen, one_mul])
  refine LinearEquiv.ofLinearMap collapse insert ?_ ?_
  · apply LinearMap.ext
    intro u
    induction u using gen_induction V (g.comp f) with
    | one x c =>
      change combine (gen V f x 1) c = gen V (g.comp f) x c
      rw [combine_gen, map_one g.hom, one_mul]
    | add u v hu hv => rw [map_add, hu, hv, map_add]
  · apply LinearMap.ext
    intro w
    induction w using gen_induction (extend V f) g with
    | one u c =>
      induction u using gen_induction V f with
      | one x b =>
        change insert (combine (gen V f x b) c) = gen (extend V f) g (gen V f x b) c
        rw [combine_gen]
        change gen (extend V f) g (gen V f x 1) (g.hom b * c) =
          gen (extend V f) g (gen V f x b) c
        rw [← balance, extend_act_gen, one_mul]
      | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
    | add u v hu hv => rw [map_add, hu, hv, map_add]

theorem flatten_gen (x : M) (b : B) (c : C) :
    flatten V f g (gen (extend V f) g (gen V f x b) c) =
      gen V (g.comp f) x (g.hom b * c) :=
  extend_act_gen V (g.comp f) x (g.hom b) c

theorem flatten_symm_gen (x : M) (c : C) :
    (flatten V f g).symm (gen V (g.comp f) x c) = gen (extend V f) g (gen V f x 1) c := rfl

theorem flatten_grade {n : ℤ} {z : Extension (extend V f) g}
    (hz : z ∈ (totalGrade (extend V f) g).part n) :
    flatten V f g z ∈ (totalGrade V (g.comp f)).part n := by
  refine grade_induction (extend V f) g hz ?_ ?_
  · intro ij k u c hu hc h
    refine grade_induction V f hu ?_ ?_
    · intro i j x b hx hb hij
      rw [flatten_gen, ← h, ← hij, add_assoc]
      exact gen_mem V (g.comp f) hx (γ.mul_mem (g.preserves hb) hc)
    · intro u v hu hv
      rw [LinearMap.map_add₂, map_add]
      exact add_mem hu hv
  · intro u v hu hv
    rw [map_add]
    exact add_mem hu hv

theorem flatten_symm_grade {n : ℤ} {z : Extension V (g.comp f)}
    (hz : z ∈ (totalGrade V (g.comp f)).part n) :
    (flatten V f g).symm z ∈ (totalGrade (extend V f) g).part n := by
  refine grade_induction V (g.comp f) hz ?_ ?_
  · intro i k x c hx hc h
    have hu := gen_mem V f hx β.one_mem
    rw [add_zero] at hu
    rw [flatten_symm_gen, ← h]
    exact gen_mem (extend V f) g hu hc
  · intro u v hu hv
    rw [map_add]
    exact add_mem hu hv

theorem flatten_act (z : Extension (extend V f) g) (d : C) :
    flatten V f g ((extend (extend V f) g).act z d) =
      (extend V (g.comp f)).act (flatten V f g z) d := by
  induction z using gen_induction (extend V f) g with
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | one u c =>
    rw [extend_act_gen]
    induction u using gen_induction V f with
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
    | one x b => rw [flatten_gen, flatten_gen, extend_act_gen, mul_assoc]

theorem flatten_symm_act (z : Extension V (g.comp f)) (d : C) :
    (flatten V f g).symm ((extend V (g.comp f)).act z d) =
      (extend (extend V f) g).act ((flatten V f g).symm z) d := by
  apply (flatten V f g).injective
  rw [flatten_act, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end GlobalResolutions.Kernel.Balanced
