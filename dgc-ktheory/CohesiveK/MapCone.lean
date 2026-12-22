module

public import CohesiveK.TriangleComparison
import Mathlib.Tactic.Abel

/-!
# Mapping cones and coefficient quasi-isomorphisms

The two columns of a cone of f : E → F have entries (D_F, 0) and (f, −D_E).
On coefficient vectors this is the ordinary cone of the constant component.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap
open Cubic.Twist (Splitting)

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w}
  {A : Positive k ι J} {E F B : Bounded A}

/-- Injectivity and surjectivity on cycles modulo boundaries of the direct sum
of the coefficient degrees. Only used with a graded chain map. -/
structure QuasiIso (E F : Bounded A) (u : E.V →ₗ[k] F.V) : Prop where
  injective : ∀ x, E.M.δ x = 0 → u x ∈ F.M.δ.range → x ∈ E.M.δ.range
  surjective : ∀ y, F.M.δ y = 0 → ∃ x, E.M.δ x = 0 ∧ y - u x ∈ F.M.δ.range

/-- The splitting records the target first and the shifted source second. -/
abbrev ConeSplitting (E F B : Bounded A) := Splitting F.M B.M (E.shift odd_one).M

/-- A realization of the cone with the given off-diagonal entry. -/
structure MapCone (E F B : Bounded A) (f : E.Space →ₗ[k] F.Space)
    (t : ConeSplitting E F B) : Prop where
  left : ∀ x, B.total (extendMap A t.i x) = extendMap A t.i (F.total x)
  right : ∀ x, B.total (extendMap A t.s x) =
    extendMap A t.i (f x) - extendMap A t.s (E.total x)

variable {f : E.Space →ₗ[k] F.Space} {t : ConeSplitting E F B}

theorem Closed.mapCone (h : Closed E F f) :
    ∃ (B : Bounded A) (t : ConeSplitting E F B), MapCone E F B f t := by
  obtain ⟨B, t, hi, hs⟩ := h.asEntry.exists_cone
  refine ⟨B, t, hi, fun x ↦ ?_⟩
  rw [hs, shift_total, LinearMap.neg_apply, map_neg, sub_eq_add_neg]

namespace MapCone

variable (h : MapCone E F B f t)

include h

theorem total_p (x : B.Space) :
    extendMap A t.p (B.total x) = -E.total (extendMap A t.p x) := by
  have e := congrArg (fun v ↦ extendMap A t.p (B.total v)) (form_decompose A t x)
  rw [map_add, h.left, h.right, map_add, map_sub, form_pi, form_pi, form_ps,
    zero_add, zero_sub] at e
  exact e.symm

theorem total_r (x : B.Space) :
    extendMap A t.r (B.total x) =
      F.total (extendMap A t.r x) + f (extendMap A t.p x) := by
  have e := congrArg (fun v ↦ extendMap A t.r (B.total v)) (form_decompose A t x)
  rw [map_add, h.left, h.right, map_add, map_sub, form_ri, form_ri, form_rs, sub_zero] at e
  exact e.symm

theorem coeff_i (x : F.V) : B.M.δ (t.i x) = t.i (F.M.δ x) :=
  congrArg Prod.fst (h.left (x, 0))

theorem coeff_s (x : E.V) :
    B.M.δ (t.s x) = t.i (constant E F f x) - t.s (E.M.δ x) :=
  congrArg Prod.fst (h.right (x, 0))

theorem coeff_p (x : B.V) : t.p (B.M.δ x) = -E.M.δ (t.p x) :=
  congrArg Prod.fst (h.total_p (x, 0))

theorem coeff_r (x : B.V) :
    t.r (B.M.δ x) = F.M.δ (t.r x) + constant E F f (t.p x) :=
  congrArg Prod.fst (h.total_r (x, 0))

/-- The coefficient cone of a quasi-isomorphism is acyclic. Lift the second
component of a cycle first, then remove the remaining cycle in the first component. -/
theorem acyclic (hf : Closed E F f) (hq : QuasiIso E F (constant E F f)) : B.M.Acyclic := by
  intro v hv
  have hx := h.coeff_p v
  rw [hv, map_zero, eq_comm, neg_eq_zero] at hx
  have hy := h.coeff_r v
  rw [hv, map_zero] at hy
  obtain ⟨u, hu⟩ := hq.injective _ hx ⟨-t.r v, by
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_right hy.symm).symm⟩
  have hz : F.M.δ (t.r v + constant E F f u) = 0 := by
    rw [map_add, hf.coefficient.δ, hu]
    exact hy.symm
  obtain ⟨x, hdx, y, hdy⟩ := hq.surjective _ hz
  refine ⟨t.i y + t.s (x - u), ?_⟩
  rw [map_add, h.coeff_i, h.coeff_s, hdy, map_sub E.M.δ, hdx, hu, zero_sub, map_neg,
    ← add_sub_assoc, ← map_add, map_sub (constant E F f)]
  have he : t.r v + constant E F f u - constant E F f x +
      (constant E F f x - constant E F f u) = t.r v := by abel
  rw [he, sub_neg_eq_add, t.decompose]

end MapCone

end CohesiveK.Bounded
