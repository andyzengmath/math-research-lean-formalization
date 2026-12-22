module

public import CohesiveK.ConeRotation

import Mathlib.Tactic.Abel

/-!
# Cones of representatives of the same morphism

If f − g = dH, the two cones are isomorphic by the change of coordinates
(y, x) ↦ (y + Hx, x). This compares arbitrary choices of graded splittings.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w} {A : Positive k ι J}
  {E F B D : Bounded A} {f g : E.Space →ₗ[k] F.Space}

namespace MapCone

variable (t : ConeSplitting E F B) (s : ConeSplitting E F D) (H : E.Space →ₗ[k] F.Space)

/-- The upper triangular matrix with diagonal identity and off-diagonal H. -/
def shear : B.Space →ₗ[k] D.Space :=
  (extendMap A s.i).comp (extendMap A t.r + H.comp (extendMap A t.p)) +
    (extendMap A s.s).comp (extendMap A t.p)

theorem shear_apply (x : B.Space) :
    shear t s H x =
      extendMap A s.i (extendMap A t.r x + H (extendMap A t.p x)) +
        extendMap A s.s (extendMap A t.p x) := rfl

theorem shear_inverse : (shear s t (-H)).comp (shear t s H) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, shear_apply, shear_apply, map_add (extendMap A s.r),
    form_ri, form_rs, add_zero, map_add (extendMap A s.p), form_pi, form_ps, zero_add,
    LinearMap.neg_apply, add_neg_cancel_right, form_decompose]
  rfl

variable {t s H}

theorem shear_closed (c : MapCone E F B f t) (d : MapCone E F D g s)
    (h : H ∈ homSpace E F (-1)) (e : commutator E F (-1) H = f - g) :
    Closed B D (shear t s H) := by
  have eq (z : E.Space) : F.total (H z) = f z - g z - H (E.total z) := by
    have he := DFunLike.congr_fun e z
    simp only [commutator_apply, zpow_neg, zpow_one, inv_neg, inv_one, neg_smul,
      one_smul, sub_neg_eq_add, LinearMap.sub_apply] at he
    exact eq_sub_of_add_eq he
  constructor
  · intro n x hx
    have hp := p_degree (E := E) (F := F) (B := B) t hx
    have hH := h.1 _ _ hp
    have hs := s_degree (E := E) (F := F) (B := D) s hp
    rw [show n + 1 + -1 = n by omega] at hH
    rw [add_sub_cancel_right] at hs
    rw [shear_apply, add_zero]
    exact add_mem (lift_mem F D s.gi (add_mem (lift_mem B F t.gr hx) hH)) hs
  · intro x a
    rw [shear_apply, shear_apply, extendMap_linear B F, extendMap_linear B E, h.2,
      ← act_add, extendMap_linear F D, extendMap_linear E D, act_add]
  · intro x
    rw [shear_apply, shear_apply, map_add, d.left, d.right, c.total_r, c.total_p,
      map_add F.total, eq, map_neg, map_neg]
    simp only [map_add, map_sub, map_neg]
    abel

/-- Homotopic closed maps have isomorphic cones on the total complexes. -/
theorem equiv_of_class_eq (c : MapCone E F B f t) (d : MapCone E F D g s)
    (hf : Closed E F f) (hg : Closed E F g) (e : hf.classOf = hg.classOf) :
    HomotopyEquiv B D := by
  obtain ⟨H, h, eq⟩ := Submodule.mem_map.mp ((hf.class_eq_iff hg).mp e)
  have eq' : commutator E F (-1) (-H) = g - f := by rw [map_neg, eq, neg_sub]
  refine ⟨_, _, c.shear_closed d h eq, d.shear_closed c (neg_mem h) eq', ?_, ?_⟩
  · rw [shear_inverse]
    exact HomotopicId.refl _
  · have inv := shear_inverse s t (-H)
    rw [neg_neg] at inv
    rw [inv]
    exact HomotopicId.refl _

end MapCone

/-- Isomorphic objects already have the same class in the triangle presentation
without any finiteness assumption on one-forms. -/
theorem HomotopyEquiv.triangleClass_eq (h : HomotopyEquiv E F) :
    E.triangleClass = F.triangleClass := by
  obtain ⟨f, g, hf, hg, hl, hr⟩ := h
  obtain ⟨C, t, c⟩ := hf.mapCone
  have q := hf.homotopy_iff.mp ⟨g, hg, hl, hr⟩
  have ac := (contractible_iff C).mpr (c.acyclic hf q)
  rw [(c.triangle hf).add, ac.triangle_zero, add_zero]

end CohesiveK.Bounded
