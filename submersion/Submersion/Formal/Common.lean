module

public import Submersion.Relations
public import Mathlib.RingTheory.Ideal.Pure

/-!
# Ideal properties from common regular divisors

The equational flatness criterion needs just one column.
The same division reduces any tensor to one pure tensor with
a regular first factor.
-/

@[expose] public section

noncomputable section

namespace Submersion.Formal

open TensorProduct

variable {R S : Type} [CommRing R] [CommRing S] {φ : R →+* S} {I : Ideal R}

/-- Common division in I, with a divisor regular in both rings. -/
def Common (φ : R →+* S) (I : Ideal R) :=
  ∀ {ι : Type} [Fintype ι] (x : ι → I), ∃ r : I, IsRegular r.val ∧ IsRegular (φ r.val) ∧
    ∃ y : ι → I, ∀ i, (x i).val = r.val * (y i).val

theorem Common.flat (h : Common φ I) : Module.Flat R I := by
  rw [Module.Flat.iff_forall_isTrivialRelation]
  intro q a x rel
  obtain ⟨r, reg, _, y, eq⟩ := h x
  refine ⟨1, fun i _ ↦ (y i).val, fun _ ↦ r, ?_, ?_⟩
  · intro i
    rw [Fin.sum_univ_one]
    exact Subtype.ext ((eq i).trans (mul_comm _ _))
  intro _
  apply reg.left
  change r.val * (∑ i, a i * (y i).val) = r.val * 0
  rw [mul_zero, Finset.mul_sum]
  have e := congrArg I.subtype rel
  rw [map_sum, map_zero] at e
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) e
  change r.val * (a i * (y i).val) = a i * (x i).val
  rw [eq, mul_left_comm]

theorem Common.idempotent (h : Common φ I) : I * I = I := by
  refine le_antisymm Ideal.mul_le_left ?_
  intro x hx
  obtain ⟨r, _, _, y, eq⟩ := h (fun _ : Unit ↦ ⟨x, hx⟩)
  rw [show x = _ from eq ()]
  exact Ideal.mul_mem_mul r.property (y ()).property

theorem Common.not_pure (h : Common φ I) (proper : (1:R) ∉ I) : ¬ I.Pure := by
  intro pure
  obtain ⟨r, reg, _⟩ := h (fun _ : Unit ↦ 0)
  obtain ⟨y, hy, eq⟩ := Ideal.exists_eq_mul_of_pure r.property
  have e : 1 = y := reg.left ((mul_one _).trans eq)
  exact proper (e.symm ▸ hy)

theorem Common.injective (h : Common φ I) :
    letI := φ.toAlgebra
    Function.Injective (multiply φ I) := by
  let _ := φ.toAlgebra
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro t killed
  obtain ⟨s, e⟩ := TensorProduct.exists_finset t
  obtain ⟨r, _, reg, y, eq⟩ := h fun i : s ↦ i.val.1
  let b := ∑ i : s, (y i).val • i.val.2
  have value : t = r ⊗ₜ[R] b := by
    unfold b
    rw [e, ← Finset.sum_attach, tmul_sum, Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have a : i.val.1 = (y i).val • r := Subtype.ext ((eq i).trans (mul_comm _ _))
    rw [a, smul_tmul]
  rw [value] at killed ⊢
  have zero : b = 0 := reg.left (show φ r.val * b = φ r.val * 0 by rw [mul_zero]; exact killed)
  rw [zero, tmul_zero]

end Submersion.Formal
