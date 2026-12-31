module

public import GlobalResolutions.BalancedConnection
public import GlobalResolutions.BalancedHom

@[expose] public section

/-!
# Scalar extension on Hom complexes

The map on generators acts on the module factor in every degree. When
computing the extended Hom differential, the two terms differentiating
the target scalar cancel.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.Balanced

variable {A B M N P : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]
  [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  [AddCommGroup P] [Module ℝ P] {α : RingGrade A} {β : RingGrade B}
  (f : ScalarMap α β) {V : Right α M} {W : Right α N} {U : Right α P}
  {m n : ℤ} {F F' : M →ₗ[ℝ] N} {G : N →ₗ[ℝ] P}

/-- Right linearity of the original map supplies the balancing identity. -/
def extendMap (hF : Morphism V W m F) : Extension V f →ₗ[ℝ] Extension W f :=
  lift V f ((gen W f).comp F) (by
    intro x a b
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hF.linear, balance])

theorem extendMap_gen (hF : Morphism V W m F) (x : M) (b : B) :
    extendMap f hF (gen V f x b) = gen W f (F x) b := rfl

theorem extendMap_morphism (hF : Morphism V W m F) :
    Morphism (extend V f) (extend W f) m (extendMap f hF) where
  degree := by
    intro i z hz
    refine grade_induction V f hz ?_ ?_
    · intro j k x b hx hb hjk
      rw [extendMap_gen, ← hjk, add_right_comm]
      exact gen_mem W f (hF.degree hx) hb
    · intro u v hu hv
      rw [map_add]
      exact add_mem hu hv
  linear := by
    intro z c
    induction z using gen_induction V f with
    | one x b => rw [extend_act_gen, extendMap_gen, extendMap_gen, extend_act_gen]
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]

theorem extendMap_id (V : Right α M) :
    extendMap f (Morphism.id V) = LinearMap.id := by
  apply gen_ext V f
  intro x b
  rfl

theorem extendMap_comp (hG : Morphism W U n G) (hF : Morphism V W m F) :
    extendMap f (hG.comp hF) = (extendMap f hG).comp (extendMap f hF) := by
  apply gen_ext V f
  intro x b
  rfl

theorem extendMap_add (hF : Morphism V W m F) (hF' : Morphism V W m F') :
    extendMap f (hF.add hF') = extendMap f hF + extendMap f hF' := by
  apply gen_ext V f
  intro x b
  simp only [extendMap_gen, LinearMap.add_apply, map_add]

theorem extendMap_smul (hF : Morphism V W m F) (c : ℝ) :
    extendMap f (hF.smul c) = c • extendMap f hF := by
  apply gen_ext V f
  intro x b
  simp only [extendMap_gen, LinearMap.smul_apply, map_smul]

/-- Extension commutes with the Hom differential for a dg scalar map. -/
theorem extendMap_homD (hF : Morphism V W m F) {d : Differential α}
    (D : Connection V d) (E : Connection W d) (e : Differential β) (h : f.Commutes d e) :
    extendMap f (hF.homD D E) =
      homD m (extendConnection f D e h) (extendConnection f E e h) (extendMap f hF) := by
  apply gen_ext V f
  intro x b
  induction x using V.grade.induction with
  | add u v hu hv => rw [map_add, LinearMap.add_apply, map_add, map_add, hu, hv]
  | hom i x hx =>
    rw [extendMap_gen, homD_apply, homD_apply, extendMap_gen,
      extendConnection_gen f E e h (hF.degree hx), extendConnection_gen f D e h hx]
    simp only [map_add, map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply,
      extendMap_gen, smul_add, smul_smul, koszul_add, mul_comm (koszul i) (koszul m),
      add_sub_add_right_eq_sub]

end GlobalResolutions.Kernel.Balanced
