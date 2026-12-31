module

public import GlobalResolutions.CEExpansion
public import GlobalResolutions.CEFiniteDual
public import Mathlib.RingTheory.Finiteness.Projective

@[expose] public section

/-!
# Reconstruction gives surjectivity, separation and a finite free retract
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A : Type*} [CommRing A] {E : ℕ → Type*} {G : ℕ → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    {P : Split A E →ₗ[A] Split A G →ₗ[A] A} {n : ℕ}

namespace Expansion

theorem pieces (h : Expansion P n) :
    ∃ (J : Type) (_ : Fintype J) (u : J → piece A G n) (v : J → piece A E n),
      ∀ c, (∑ j, onPieces P n (v j) c • u j) = c := by
  obtain ⟨J, hJ, u, v, hu, hv, hr⟩ := h
  refine ⟨J, hJ, fun j => ⟨u j, hu j⟩, fun j => ⟨v j, hv j⟩, ?_⟩
  intro c
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact hr c.val c.property

theorem surjective (h : Expansion P n) : Function.Surjective (onPieces P n) := by
  obtain ⟨J, _, u, v, hr⟩ := h.pieces
  intro L
  refine ⟨∑ j, L (u j) • v j, ?_⟩
  apply LinearMap.ext
  intro c
  rw [LinearMap.map_sum₂]
  conv_rhs => rw [← hr c, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem separates (h : Expansion P n) : Function.Injective (onPieces P.flip n) := by
  obtain ⟨J, _, u, v, hr⟩ := h.pieces
  intro x y hxy
  calc
    x = ∑ j, onPieces P n (v j) x • u j := (hr x).symm
    _ = ∑ j, onPieces P n (v j) y • u j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (fun a : A => a • u j) (LinearMap.congr_fun hxy (v j))
    _ = y := hr y

theorem finite_projective (h : Expansion P n) :
    Module.Finite A (piece A G n) ∧ Module.Projective A (piece A G n) := by
  obtain ⟨J, _, u, v, hr⟩ := h.pieces
  let read : piece A G n →ₗ[A] J → A := LinearMap.pi (fun j => onPieces P n (v j))
  let write : (J → A) →ₗ[A] piece A G n :=
    { toFun := fun a => ∑ j, a j • u j
      map_add' := by
        intro a b
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro b a
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hw : write.comp read = LinearMap.id := LinearMap.ext hr
  exact ⟨Module.Finite.of_surjective write (LinearMap.surjective_of_comp_eq_id read write hw),
    Module.Projective.of_split read write hw⟩

end Expansion

end GlobalResolutions.Kernel.CE
