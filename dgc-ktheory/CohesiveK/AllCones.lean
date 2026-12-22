module

public import CohesiveK.FullConnection
public import CohesiveK.Rotated
public import CohesiveK.BoundedMaps
import Mathlib.Tactic.Abel

/-!
# Existence of cones on the extended module

For every closed degree-one entry construct the entire upper triangular differential.
Recovery on the graded direct sum turns this operator into a bounded connection.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap
open Cubic.Twist (Splitting)

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w}
  {A : Positive k ι J} {E F G : Bounded A}

section

variable (E F G : Bounded A) (t : Splitting E.M F.M G.M)
  (f : G.Space →ₗ[k] E.Space)

/-- Cone differential in the graded splitting t. -/
def block : Module.End k F.Space :=
  (extendMap A t.i).comp (E.total.comp (extendMap A t.r) + f.comp (extendMap A t.p)) +
  (extendMap A t.s).comp (G.total.comp (extendMap A t.p))

theorem block_left (x : E.Space) :
    block E F G t f (extendMap A t.i x) = extendMap A t.i (E.total x) := by
  simp [block, form_ri, form_pi]

theorem block_right (y : G.Space) :
    block E F G t f (extendMap A t.s y) = extendMap A t.i (f y) + extendMap A t.s (G.total y) := by
  simp [block, form_rs, form_ps]

variable {f}

theorem block_rule (h : RightLinear G E f) (v : F.Space) (a : A.P) :
    block E F G t f (F.act v a) =
      F.act (block E F G t f v) a + F.act (F.parity v) (A.d a) := by
  rw [← form_decompose A t v, act_add, map_add, map_add, map_add,
    extendMap_sign_zero (E := E) (F := F) t.gi, extendMap_sign_zero (E := G) (F := F) t.gs,
    ← extendMap_linear E F, ← extendMap_linear G F, block_left, block_right, block_left,
    block_right, E.signed_rule, G.signed_rule, h]
  simp only [map_add, act_add]
  rw [extendMap_linear E F, extendMap_linear E F, extendMap_linear E F, extendMap_linear G F,
    extendMap_linear G F]
  abel

theorem block_differential (h : ClosedOne G E f) : F.Differential (block E F G t f) := by
  refine ⟨?_, block_rule E F G t h.linear, ?_⟩
  · intro j x hx
    have r := lift_mem F E t.gr hx
    have p := lift_mem F G t.gp hx
    exact add_mem (lift_mem E F t.gi (add_mem (E.total_degree _ _ r) (h.degree _ _ p)))
      (lift_mem G F t.gs (G.total_degree _ _ p))
  · intro x
    rw [← form_decompose A t x, map_add, block_left, block_right, map_add, map_add,
      block_left, block_left, block_right, E.square_zero, G.square_zero, map_zero, map_zero,
      zero_add, add_zero, ← map_add, h.comm, map_zero]

end

/-- There is a cone with the prescribed entry, including all its higher terms. -/
theorem ClosedOne.exists_cone {f : G.Space →ₗ[k] E.Space} (h : ClosedOne G E f) :
    ∃ (F : Bounded A) (t : Splitting E.M F.M G.M),
      (∀ x, F.total (extendMap A t.i x) = extendMap A t.i (E.total x)) ∧
      ∀ y, F.total (extendMap A t.s y) = extendMap A t.i (f y) + extendMap A t.s (G.total y) := by
  let F := bare A (Cubic.Twist.sumTwist E.M G.M).underlying
  let u := Cubic.Twist.sumSplitting E.M G.M
  let t : Splitting E.M F.M G.M :=
    ⟨u.i, u.r, u.s, u.p, u.gi, u.gr, u.gs, u.gp, u.ri, u.rs, u.pi, u.ps, u.decompose⟩
  have hd := block_differential E F G t h
  let B := hd.recover
  let s : Splitting E.M B.M G.M :=
    ⟨t.i, t.r, t.s, t.p, t.gi, t.gr, t.gs, t.gp, t.ri, t.rs, t.pi, t.ps, t.decompose⟩
  have eq : B.total = block E F G t f := hd.recover_total
  refine ⟨B, s, ?_, ?_⟩
  · intro x
    rw [eq]
    exact block_left E F G t f x
  · intro y
    rw [eq]
    exact block_right E F G t f y

end CohesiveK.Bounded
