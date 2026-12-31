module

public import GlobalResolutions.BalancedConjugate

@[expose] public section

/-!
# From a right action to forms on the left

For homogeneous x and b, an interchange moves the right scalar b across
the total degree of x. The transported formulas then hold for arbitrary
module arguments.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Balanced

variable {B M N L K : Type*} [Ring B] [Algebra ℝ B]
  [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  [AddCommGroup L] [Module ℝ L] [Module B L]
  [AddCommGroup K] [Module ℝ K] [Module B K]
  {β : RingGrade B} {V : Right β M} {W : Right β N}
  {p : M ≃ₗ[ℝ] L} {q : N ≃ₗ[ℝ] K}

def Interchanges (V : Right β M) (p : M ≃ₗ[ℝ] L) : Prop :=
  ∀ {i j : ℤ} {x : M} {b : B}, x ∈ V.grade.part i → b ∈ β.grade.part j →
    p (V.act x b) = koszul (i * j) • b • p x

theorem Interchanges.smul (hp : Interchanges V p) {i j : ℤ} {x : M} {b : B}
    (hx : x ∈ V.grade.part i) (hb : b ∈ β.grade.part j) :
    b • p x = koszul (i * j) • p (V.act x b) := by
  rw [hp hx hb, smul_smul, koszul_sq, one_smul]

theorem Interchanges.degree (hp : Interchanges V p) {i j : ℤ} {y : L} {b : B}
    (hb : b ∈ β.grade.part j) (hy : y ∈ (V.grade.transfer p).part i) :
    b • y ∈ (V.grade.transfer p).part (j + i) := by
  obtain ⟨x, hx, rfl⟩ := hy
  change b • p x ∈ _
  rw [hp.smul hx hb, add_comm]
  exact Submodule.smul_of_tower_mem _ _ (Submodule.mem_map.mpr ⟨_, V.act_mem hx hb, rfl⟩)

private theorem action_sign (i m j : ℤ) :
    koszul (i * j) * koszul ((i + m) * j) = koszul (m * j) := by
  rw [add_mul, koszul_add, ← mul_assoc, koszul_sq, one_mul]

private theorem derivation_sign (i j : ℤ) :
    koszul (i * j) * (koszul i * koszul (i * (j + 1))) = 1 := by
  rw [mul_add, mul_one, koszul_add, mul_left_comm (koszul i), koszul_sq, mul_one, koszul_sq]

theorem Interchanges.leibniz (hp : Interchanges V p) {d : Differential β}
    (D : Connection V d) {j : ℤ} {b : B} (hb : b ∈ β.grade.part j) (y : L) :
    conjugate p p D.toLinearMap (b • y) =
      d.toLinearMap b • y + koszul j • b • conjugate p p D.toLinearMap y := by
  obtain ⟨x, rfl⟩ := p.surjective y
  induction x using V.grade.induction with
  | add u v hu hv =>
    simp only [map_add, smul_add, hu, hv]
    exact add_add_add_comm _ _ _ _
  | hom i x hx =>
    rw [hp.smul hx hb, map_zsmul, conjugate_apply, D.leibniz hx, map_add, map_zsmul,
      hp (D.degree hx) hb, hp hx (d.degree hb), smul_add, smul_smul, action_sign, one_mul,
      smul_smul (koszul i), smul_smul, derivation_sign, one_smul, conjugate_apply, add_comm]

theorem Interchanges.linear (hp : Interchanges V p) (hq : Interchanges W q)
    {m : ℤ} {F : M →ₗ[ℝ] N} (hF : Morphism V W m F)
    {j : ℤ} {b : B} (hb : b ∈ β.grade.part j) (y : L) :
    conjugate p q F (b • y) = koszul (m * j) • b • conjugate p q F y := by
  obtain ⟨x, rfl⟩ := p.surjective y
  induction x using V.grade.induction with
  | add u v hu hv => simp only [map_add, smul_add, hu, hv]
  | hom i x hx =>
    rw [hp.smul hx hb, map_zsmul, conjugate_apply, hF.linear, hq (hF.degree hx) hb,
      smul_smul, action_sign, conjugate_apply]

end GlobalResolutions.Kernel.Balanced
