module

public import CohesiveK.ProjectiveConnection
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Finite projective right coefficients and extension of scalars

Choose a finite free cover of each projective right module and split it
over the coefficient ring. The entries of the resulting idempotent act on
the left of the columns of forms, including when A⁰ is noncommutative.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga

open Module Function MulOpposite

universe u v w t

/-- Free coordinates and a splitting over R, before any scalar extension.
The right module structure is expressed as a left action of the opposite ring. -/
structure Frame (R : Type v) [Ring R] (M : Type w) [AddCommGroup M] [Module Rᵐᵒᵖ M] where
  size : ℕ
  embed : M →ₗ[Rᵐᵒᵖ] (Fin size → Rᵐᵒᵖ)
  project : (Fin size → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] M
  split : LeftInverse project embed

namespace Frame

variable {R : Type v} [Ring R] {M : Type w} [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- Finite generation and projectivity suffice to choose a frame. -/
theorem exists_frame (R : Type v) [Ring R] (M : Type w) [AddCommGroup M]
    [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M] [Module.Projective Rᵐᵒᵖ M] :
    Nonempty (Frame R M) := by
  obtain ⟨n, p, surj⟩ := Module.Finite.exists_fin' Rᵐᵒᵖ M
  obtain ⟨i, h⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  exact ⟨⟨n, i, p, fun x ↦ DFunLike.congr_fun h x⟩⟩

variable (F : Frame R M)

def gen (i : Fin F.size) : M := F.project (Pi.single i 1)

theorem resolve (x : M) : ∑ i, F.embed x i • F.gen i = x := by
  have total : ∑ i, F.embed x i • Pi.single i (1 : Rᵐᵒᵖ) = F.embed x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [gen, ← map_smul, ← map_sum]
  rw [total, F.split]

/-- The matrix entry acts by left multiplication on the free right module. -/
def entry (i j : Fin F.size) : R := (F.embed (F.gen j) i).unop

theorem coeff_identity (i : Fin F.size) (x : M) :
    ∑ l, F.entry i l * (F.embed x l).unop = (F.embed x i).unop := by
  apply op_injective
  have h := congrArg (fun y ↦ F.embed y i) (F.resolve x)
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [← opAddEquiv_apply, map_sum]
  simp only [opAddEquiv_apply, op_mul, entry, op_unop]
  exact h

theorem idem (i j : Fin F.size) : ∑ l, F.entry i l * F.entry l j = F.entry i j :=
  F.coeff_identity i (F.gen j)

end Frame

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Dga k A} {T : Type t} {M : T → Type w} [∀ i, AddCommGroup (M i)]
  [∀ i, Module B.coefficientsᵐᵒᵖ (M i)] (F : ∀ i, Frame B.coefficients (M i))

/-- Concatenate the finitely many shifted free frames. -/
abbrev Index := Σ i, Fin (F i).size

abbrev shifts (degree : T → ℤ) (i : Index F) := degree i.1

/-- Extend the entries along A⁰ → A. Each block acts in its own coefficient degree. -/
def matrix : Module.End k (Index F → A) where
  toFun x i := ∑ j, ((F i.1).entry i.2 j : A) * x ⟨i.1, j⟩
  map_add' x y := by
    funext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp [Finset.smul_sum]

theorem matrix_apply (x : Index F → A) (t : T) (i : Fin (F t).size) :
    matrix F x ⟨t, i⟩ = ∑ j, ((F t).entry i j : A) * x ⟨t, j⟩ := rfl

theorem matrix_square (x : Index F → A) : matrix F (matrix F x) = matrix F x := by
  funext ⟨t, i⟩
  have e (j : Fin (F t).size) :
      ∑ l, ((F t).entry i l : A) * ((F t).entry l j : A) = ((F t).entry i j : A) := by
    simpa using congrArg (fun r : B.coefficients ↦ (r : A)) ((F t).idem i j)
  simp only [matrix_apply, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, e]

/-- Extension along A⁰ → A preserves the projection by the matrix identity. -/
def extended (degree : T → ℤ) : B.Projector (shifts F degree) where
  p := matrix F
  degree := by
    intro n x hx
    rintro ⟨t, i⟩
    rw [matrix_apply]
    apply Submodule.sum_mem
    intro j _
    have c : ((F t).entry i j : A) ∈ B.part 0 := ((F t).entry i j).property
    have h := SetLike.mul_mem_graded c (hx ⟨t, j⟩)
    rw [zero_add] at h
    exact h
  linear := by
    intro x a
    funext ⟨t, i⟩
    change matrix F (act k a x) ⟨t, i⟩ = matrix F x ⟨t, i⟩ * a
    rw [matrix_apply, matrix_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  idem := matrix_square F

end CohesiveK.Dga
