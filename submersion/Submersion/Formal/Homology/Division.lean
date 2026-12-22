module

public import Submersion.Formal.Common
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Ideal.Operations

/-!
# A single regular divisor in an ideal multiple of any module

The residual element is itself an ideal multiple. This extra
condition is needed at the augmentation of a resolution.
-/

@[expose] public section

noncomputable section

namespace Submersion.Formal.Homology

variable {R S M N : Type} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {φ : R →+* S} {I : Ideal R}

def Killed (I : Ideal R) (M : Type) [AddCommGroup M] [Module R M] :=
  ∀ r ∈ I, ∀ x : M, r • x = 0

theorem multiple (h : Common φ I) {x : M} (hx : x ∈ I • (⊤ : Submodule R M)) :
    ∃ r ∈ I, IsRegular r ∧ IsRegular (φ r) ∧
      ∃ y ∈ I • (⊤ : Submodule R M), x = r • y := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha v _
    obtain ⟨r, reg, good, u, e⟩ := h (fun _ : Unit ↦ ⟨a,ha⟩)
    refine ⟨r, r.property, reg, good, (u ()).val • v,
      Submodule.smul_mem_smul (u ()).property Submodule.mem_top, ?_⟩
    rw [← mul_smul, ← show a = _ from e ()]
  · rintro x y ⟨a, ha, _, _, v, _, rfl⟩ ⟨b, hb, _, _, w, _, rfl⟩
    obtain ⟨r, reg, good, u, e⟩ := h ![⟨a,ha⟩,⟨b,hb⟩]
    have e₀ : a = r.val * (u 0).val := e 0
    have e₁ : b = r.val * (u 1).val := e 1
    refine ⟨r, r.property, reg, good, (u 0).val • v + (u 1).val • w,
      Submodule.add_mem _ (Submodule.smul_mem_smul (u 0).property Submodule.mem_top)
        (Submodule.smul_mem_smul (u 1).property Submodule.mem_top), ?_⟩
    rw [e₀, e₁, smul_add, mul_smul, mul_smul]

def Cancel (I : Ideal R) (g : M →ₗ[R] N) :=
  ∀ r ∈ I, IsRegular r → ∀ y ∈ I • (⊤ : Submodule R M), r • g y = 0 → g y = 0

theorem cancel_flat [Module.Flat R N] (I : Ideal R) (g : M →ₗ[R] N) : Cancel I g :=
  fun _ _ reg _ _ eq ↦ (Module.Flat.isSMulRegular_of_isRegular reg).right_eq_zero_of_smul eq

theorem cancel_killed (k : Killed I N) (g : M →ₗ[R] N) : Cancel I g := by
  intro _ _ _ y hy _
  refine Submodule.smul_induction_on hy ?_ ?_
  · intro a ha x _
    rw [map_smul, k a ha]
  · intro v w hv hw
    rw [map_add, hv, hw, zero_add]

end Submersion.Formal.Homology
