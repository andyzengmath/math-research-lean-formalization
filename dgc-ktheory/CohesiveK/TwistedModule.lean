module

public import CohesiveK.BoundedMaps
public import CohesiveK.FullConnection
public import CohesiveK.HomComplex

import Mathlib.Tactic.Abel

/-!
# Twisted modules over a point

Subtract a reference differential. The difference is right-linear and the
square of the new differential is the Maurer–Cartan expression. With the
canonical reference this gives the objects of §2 on the same carriers.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap TensorProduct

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w}
  {A : Positive k ι J} (E : Bounded A)

/-- The free graded module with the canonical differential d_V. -/
abbrev canonical : Bounded A :=
  bare A ⟨{ E.M with
    δ := 0
    X := 0
    Y := 0
    δ_mem _ _ _ := zero_mem _
    X_mem _ _ _ := zero_mem _
    Y_mem _ _ _ := zero_mem _
    δ_sq _ := rfl
    horizontal _ := rfl
    curvature _ := by simp }, rfl, rfl⟩

theorem canonical_generator (x : E.V) : E.canonical.total (x, 0) = 0 := by
  rw [total_apply, map_zero, add_zero]
  rfl

theorem canonical_tmul {n : ℤ} {x : E.V} (hx : x ∈ E.M.piece n) (a : A.P) :
    E.canonical.total (0, x ⊗ₜ[k] a) = (0, ((-1 : k) ^ n • x) ⊗ₜ[k] A.d a) := by
  rw [total_apply, Positive.onForms_tmul]
  change ((0 : E.V), 0 + (0 ⊗ₜ[k] a + E.M.sign x ⊗ₜ[k] A.d a + A.right a 0)) = _
  rw [E.M.sign_on _ _ hx, zero_tmul, zero_add, map_zero, add_zero, zero_add]

/-- Right-linear perturbations, with no triangularity condition on the entries. -/
def MaurerCartan (α : Module.End k E.Space) : Prop :=
  α ∈ homSpace E E 1 ∧ commutator E E 1 α + α.comp α = 0

theorem perturbation_square (α : Module.End k E.Space) :
    (E.total + α).comp (E.total + α) = commutator E E 1 α + α.comp α := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, commutator_apply, zpow_one, neg_smul,
    one_smul, map_add, E.square_zero, zero_add, sub_neg_eq_add]
  abel

theorem differential_add_iff (α : Module.End k E.Space) :
    E.Differential (E.total + α) ↔ E.MaurerCartan α := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro n x hx
      have mem := sub_mem (h.degree _ _ hx) (E.total_degree _ _ hx)
      rwa [LinearMap.add_apply, add_sub_cancel_left] at mem
    · intro x p
      have he := h.leibniz x p
      rw [LinearMap.add_apply, signed_rule, LinearMap.add_apply, act_add, add_right_comm] at he
      exact add_left_cancel (add_right_cancel he)
    · rw [← E.perturbation_square]
      exact LinearMap.ext h.square
  · rintro ⟨⟨hd, hl⟩, hs⟩
    rw [← E.perturbation_square] at hs
    refine ⟨fun n x hx ↦ add_mem (E.total_degree _ _ hx) (hd n x hx), ?_,
      fun x ↦ DFunLike.congr_fun hs x⟩
    intro x p
    rw [LinearMap.add_apply, signed_rule, hl, LinearMap.add_apply, act_add]
    abel

/-- The full Leibniz and square-zero conditions are equivalent to a unique
twisting operator on the graded free module with canonical differential. -/
theorem twisted_iff (D : Module.End k E.Space) :
    E.Differential D ↔ ∃! α, E.canonical.MaurerCartan α ∧ D = E.canonical.total + α := by
  constructor
  · intro h
    have eq : D = E.canonical.total + (D - E.canonical.total) := (add_sub_cancel _ _).symm
    refine ⟨D - E.canonical.total, ⟨?_, eq⟩, ?_⟩
    · rw [← differential_add_iff, ← eq]
      exact ⟨h.degree, h.leibniz, h.square⟩
    · rintro β ⟨_, he⟩
      rw [he, add_sub_cancel_left]
  · rintro ⟨α, ⟨h, rfl⟩, _⟩
    have d := (E.canonical.differential_add_iff α).mpr h
    exact ⟨d.degree, d.leibniz, d.square⟩

/-- Applying the converse normal form to a twisted differential recovers
a cohesive module with exactly that total operator. -/
theorem MaurerCartan.realize {E : Bounded A} {α : Module.End k E.Space}
    (h : E.MaurerCartan α) :
    ∃ d : E.Differential (E.total + α), d.recover.total = E.total + α :=
  ⟨(E.differential_add_iff α).mpr h, Differential.recover_total _⟩

end CohesiveK.Bounded
