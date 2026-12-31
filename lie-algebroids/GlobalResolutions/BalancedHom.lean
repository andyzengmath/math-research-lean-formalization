module

public import GlobalResolutions.BalancedDifferential

@[expose] public section

/-!
# Hom complexes of right dg modules

The two Leibniz terms involving the differential of the scalar have equal
signs before subtraction. The signed commutator is therefore right-linear
on all inputs.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Balanced

variable {A M N P : Type*} [Ring A] [Algebra ℝ A]
  [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  [AddCommGroup P] [Module ℝ P] {α : RingGrade A}
  {V : Right α M} {W : Right α N} {U : Right α P}
  {d : Differential α} {m n : ℤ} {F F' : M →ₗ[ℝ] N} {G : N →ₗ[ℝ] P}

theorem Morphism.id (V : Right α M) : Morphism V V 0 LinearMap.id where
  degree := by
    intro i x hx
    rw [add_zero]
    exact hx
  linear := fun _ _ => rfl

theorem Morphism.add (hF : Morphism V W m F) (hF' : Morphism V W m F') :
    Morphism V W m (F + F') where
  degree := fun hx => add_mem (hF.degree hx) (hF'.degree hx)
  linear := by
    intro x a
    simp only [LinearMap.add_apply, hF.linear, hF'.linear, map_add]

theorem Morphism.smul (hF : Morphism V W m F) (c : ℝ) : Morphism V W m (c • F) where
  degree := fun hx => Submodule.smul_mem _ c (hF.degree hx)
  linear := by
    intro x a
    simp only [LinearMap.smul_apply, hF.linear, map_smul]

theorem Morphism.comp (hG : Morphism W U n G) (hF : Morphism V W m F) :
    Morphism V U (n + m) (G.comp F) where
  degree := by
    intro i x hx
    rw [add_comm n m, ← add_assoc]
    exact hG.degree (hF.degree hx)
  linear := by
    intro x a
    simp only [LinearMap.comp_apply, hF.linear, hG.linear]

/-- The Hom differential with source connection D and target connection E. -/
def homD (m : ℤ) (D : Connection V d) (E : Connection W d) (F : M →ₗ[ℝ] N) :
    M →ₗ[ℝ] N :=
  (E.toLinearMap.comp F) - koszul m • (F.comp D.toLinearMap)

theorem homD_apply (m : ℤ) (D : Connection V d) (E : Connection W d) (F : M →ₗ[ℝ] N) (x : M) :
    homD m D E F x = E.toLinearMap (F x) - koszul m • F (D.toLinearMap x) := rfl

theorem Morphism.homD (hF : Morphism V W m F) (D : Connection V d) (E : Connection W d) :
    Morphism V W (m + 1) (homD m D E F) where
  degree := by
    intro i x hx
    have h₁ := E.degree (hF.degree hx)
    have h₂ := hF.degree (D.degree hx)
    rw [add_assoc] at h₁
    rw [add_assoc, add_comm 1 m] at h₂
    exact sub_mem h₁ (Submodule.smul_of_tower_mem _ (koszul m) h₂)
  linear := by
    intro x a
    induction x using V.grade.induction with
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
    | hom i x hx =>
      simp only [homD_apply, hF.linear, E.leibniz (hF.degree hx), D.leibniz hx,
        map_add, map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_add, smul_smul, koszul_add, mul_comm (koszul i) (koszul m),
        add_sub_add_right_eq_sub]

theorem homD_square (m : ℤ) (D : Connection V d) (E : Connection W d) (F : M →ₗ[ℝ] N) :
    homD (m + 1) D E (homD m D E F) = 0 := by
  apply LinearMap.ext
  intro x
  simp only [homD_apply, map_sub, map_zsmul, E.square, D.square, map_zero, smul_zero,
    sub_zero, koszul_add_one, neg_smul, zero_sub, sub_self, LinearMap.zero_apply]

theorem homD_comp (n m : ℤ) (D : Connection V d) (E : Connection W d)
    (K : Connection U d) (G : N →ₗ[ℝ] P) (F : M →ₗ[ℝ] N) :
    homD (n + m) D K (G.comp F) =
      (homD n E K G).comp F + koszul n • (G.comp (homD m D E F)) := by
  apply LinearMap.ext
  intro x
  simp only [homD_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    map_sub, map_zsmul, smul_sub, smul_smul, koszul_add, sub_add_sub_cancel]

end GlobalResolutions.Kernel.Balanced
