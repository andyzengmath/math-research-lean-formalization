module

public import CohesiveK.ExactTriangle
public import CohesiveK.HomComplex

import Mathlib.Tactic.Abel

/-!
# Ordinary cone triangles in their original order

For C = Cone(f) the negative projection C → E has degree one. Its extension
of C by E has an extra contractible pair. Cancelling it by explicit total
maps puts the three objects in the order E, F, C.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap
open Cubic.Twist (Splitting)

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w}
  {A : Positive k ι J} {E F C D : Bounded A}

theorem HomotopicId.refl (E : Bounded A) : HomotopicId E LinearMap.id := by
  rw [homotopicId_iff, sub_self]
  exact zero_mem _

theorem HomotopyEquiv.symm (h : HomotopyEquiv E F) : HomotopyEquiv F E := by
  obtain ⟨f, g, hf, hg, hl, hr⟩ := h
  exact ⟨g, f, hg, hf, hr, hl⟩

namespace MapCone

variable {f : E.Space →ₗ[k] F.Space} {t : ConeSplitting E F C} (c : MapCone E F C f t)

include c in
theorem connecting : ClosedOne C E (-(extendMap A t.p)) := by
  constructor
  · intro n x hx
    exact neg_mem (p_degree (E := E) (F := F) (B := C) t hx)
  · intro x a
    rw [LinearMap.neg_apply, LinearMap.neg_apply, extendMap_linear C E, act_neg]
  · intro x
    rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, c.total_p, neg_neg, neg_add_cancel]

include c in
/-- Suppose the second cone has coordinates (e, y, x) and differential
(De − x, Dy + f x, −Dx). Its retraction to F is (e, y, x) ↦ y + f e. -/
theorem cancel_pair (hf : Closed E F f) (s : Splitting E.M D.M C.M)
    (left : ∀ x, D.total (extendMap A s.i x) = extendMap A s.i (E.total x))
    (right : ∀ x, D.total (extendMap A s.s x) =
      extendMap A s.i (-(extendMap A t.p) x) + extendMap A s.s (C.total x)) :
    HomotopyEquiv F D := by
  have hp (x : D.Space) :
      extendMap A s.p (D.total x) = C.total (extendMap A s.p x) := by
    have e := congrArg (fun z ↦ extendMap A s.p (D.total z)) (form_decompose A s x)
    rw [map_add, left, right, map_add, map_add, form_pi, form_pi, form_ps, zero_add,
      zero_add] at e
    exact e.symm
  have hr (x : D.Space) : extendMap A s.r (D.total x) =
      E.total (extendMap A s.r x) - extendMap A t.p (extendMap A s.p x) := by
    have e := congrArg (fun z ↦ extendMap A s.r (D.total z)) (form_decompose A s x)
    rw [map_add, left, right, map_add, map_add, form_ri, form_ri, form_rs, add_zero,
      ← sub_eq_add_neg] at e
    exact e.symm
  let j := (extendMap A s.s).comp (extendMap A t.i)
  let r := (extendMap A t.r).comp (extendMap A s.p) + f.comp (extendMap A s.r)
  let H := (extendMap A s.s).comp ((extendMap A t.s).comp (extendMap A s.r))
  have hj (y : F.Space) : j y = extendMap A s.s (extendMap A t.i y) := rfl
  have rr (x : D.Space) : r x =
      extendMap A t.r (extendMap A s.p x) + f (extendMap A s.r x) := rfl
  have hh (x : D.Space) : H x =
      extendMap A s.s (extendMap A t.s (extendMap A s.r x)) := rfl
  refine ⟨j, r, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, H, ?_, ?_, ?_⟩
  · intro n y hy
    rw [add_zero]
    exact lift_mem C D s.gs (lift_mem F C t.gi hy)
  · intro y a
    rw [hj, hj, extendMap_linear F C, extendMap_linear C D]
  · intro y
    rw [hj, hj, right, form_pi, neg_zero, map_zero, zero_add, c.left]
  · intro n x hx
    have hy := lift_mem C F t.gr (lift_mem D C s.gp hx)
    rw [add_zero, rr]
    exact add_mem hy (by simpa only [add_zero] using hf.degree n _ (lift_mem D E s.gr hx))
  · intro x a
    rw [rr, rr, extendMap_linear D C, extendMap_linear C F, extendMap_linear D E, hf.linear,
      act_add]
  · intro x
    rw [rr, rr, map_add, hf.comm, hp, hr, c.total_r, map_sub]
    abel
  · have eq : r.comp j = LinearMap.id := by
      apply LinearMap.ext
      intro y
      rw [LinearMap.comp_apply, rr, hj, form_ps, form_ri, form_rs, map_zero, add_zero]
      rfl
    rw [eq]
    exact HomotopicId.refl F
  · intro n x hx
    exact lift_mem C D s.gs
      (s_degree (E := E) (F := F) (B := C) t (lift_mem D E s.gr hx))
  · intro x a
    rw [hh, hh, extendMap_linear D E, extendMap_linear E C, extendMap_linear C D]
  · intro x
    rw [LinearMap.comp_apply, hj, rr, map_add, map_add, hh, hh, right, form_ps, c.right,
      hr, map_sub, map_sub, map_sub, map_neg]
    conv_rhs =>
      lhs
      rw [← form_decompose A s x]
      rhs
      rw [← form_decompose A t (extendMap A s.p x), map_add]
    abel

end MapCone

/-- Every ordinary mapping cone yields the object triple E, F, Cone(f). -/
theorem MapCone.triangle {f : E.Space →ₗ[k] F.Space} {t : ConeSplitting E F C}
    (c : MapCone E F C f t) (hf : Closed E F f) : Triangle E F C := by
  obtain ⟨D, s, left, right⟩ := c.connecting.exists_cone
  exact ⟨E, D, C, .refl _, c.cancel_pair (D := D) hf s left right, .refl _,
    s, _, c.connecting, left, right⟩

/-- Conversely, each strict exact sequence is represented in ordinary order
by the cone of its first arrow. -/
theorem ShortExact.orderedCone {G : Bounded A} (h : ShortExact E F G) :
    ∃ (f : E.Space →ₗ[k] F.Space) (C : Bounded A) (t : ConeSplitting E F C),
      Closed E F f ∧ MapCone E F C f t ∧ HomotopyEquiv C G := by
  obtain ⟨i, p, hi, hp, inj, e, surj⟩ := h
  have zero (x : E.Space) : extendMap A p (extendMap A i x) = 0 := by
    have eq : p.comp i = 0 := LinearMap.ext e.apply_apply_eq_zero
    rw [extendMap_comp, eq, extendMap_zero]
  obtain ⟨C, t, q, c, hq, ⟨g, hg, hl, hr⟩, _⟩ :=
    exact_triangle hi.closed hp.closed zero inj e surj
  exact ⟨_, C, t, hi.closed, c, q, g, hq, hg, hl, hr⟩

end CohesiveK.Bounded
