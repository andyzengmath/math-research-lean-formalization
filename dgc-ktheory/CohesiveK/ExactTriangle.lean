module

public import CohesiveK.HomotopyCriterion
import Mathlib.Tactic.Abel

/-!
# Exact coefficient sequences and triangles

For closed maps i and p, the projection of the cone to the third object is
(p, 0). Its constant term is a quasi-isomorphism if the coefficient sequence
is exact. The identity pi = 0 is required on all forms.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w}
  {A : Positive k ι J} {E F G B : Bounded A}
  {i : E.Space →ₗ[k] F.Space} {p : F.Space →ₗ[k] G.Space}
  {t : ConeSplitting E F B}

theorem MapCone.projection_closed (c : MapCone E F B i t)
    (hp : Closed F G p) (zero : ∀ v, p (i v) = 0) :
    Closed B G (p.comp (extendMap A t.r)) := by
  constructor
  · intro n v hv
    exact hp.degree n _ (lift_mem B F t.gr hv)
  · intro v a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, extendMap_linear B F, hp.linear]
  · intro v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, c.total_r, map_add, zero, add_zero, hp.comm]

theorem MapCone.projection_quasiIso (c : MapCone E F B i t)
    (hi : Closed E F i) (hp : Closed F G p)
    (inj : Injective (constant E F i)) (e : Exact (constant E F i) (constant F G p))
    (surj : Surjective (constant F G p)) :
    QuasiIso B G (constant B G (p.comp (extendMap A t.r))) := by
  have proj (v : B.V) : constant B G (p.comp (extendMap A t.r)) v =
      constant F G p (t.r v) := by
    change (p (t.r v, t.r.rTensor A.P 0)).1 = (p (t.r v, 0)).1
    rw [map_zero]
  constructor
  · rintro v hv ⟨z, hz⟩
    rw [proj] at hz
    obtain ⟨y, hy⟩ := surj z
    obtain ⟨x, hx⟩ := (e (t.r v - F.M.δ y)).mp (by
      rw [map_sub, ← hp.coefficient.δ, hy, hz, sub_self])
    have hδ : E.M.δ x = -t.p v := by
      have eq := c.coeff_r v
      rw [hv, map_zero] at eq
      apply inj
      rw [← hi.coefficient.δ, hx, map_sub, F.M.δ_sq, sub_zero, map_neg]
      exact eq_neg_of_add_eq_zero_left eq.symm
    refine ⟨t.i y + t.s x, ?_⟩
    rw [map_add, c.coeff_i, c.coeff_s, hx, hδ, map_neg, sub_neg_eq_add, ← add_assoc,
      ← map_add, add_sub_cancel, t.decompose]
  · intro z hz
    obtain ⟨y, hy⟩ := surj z
    obtain ⟨x, hx⟩ := (e (F.M.δ y)).mp (by rw [← hp.coefficient.δ, hy, hz])
    have hδ : E.M.δ x = 0 := by
      apply inj
      rw [← hi.coefficient.δ, hx, F.M.δ_sq, map_zero]
    refine ⟨t.i y - t.s x, ?_, 0, ?_⟩
    · rw [map_sub, c.coeff_i, c.coeff_s, hx, hδ, map_zero, sub_zero, sub_self]
    · rw [proj, map_sub, t.ri, t.rs, sub_zero, hy, sub_self, map_zero]

/-- Corollary 4.2 on total right modules over a point. The map to G is a
homotopy equivalence which strictly recovers the given second arrow on F. -/
theorem exact_triangle (hi : Closed E F i) (hp : Closed F G p) (zero : ∀ v, p (i v) = 0)
    (inj : Injective (constant E F i)) (e : Exact (constant E F i) (constant F G p))
    (surj : Surjective (constant F G p)) :
    ∃ (B : Bounded A) (t : ConeSplitting E F B) (q : B.Space →ₗ[k] G.Space),
      MapCone E F B i t ∧ Closed B G q ∧ HasInverse B G q ∧
        ∀ x, q (extendMap A t.i x) = p x := by
  obtain ⟨B, t, c⟩ := hi.mapCone
  have hq := c.projection_closed hp zero
  exact ⟨B, t, _, c, hq, hq.homotopy_iff.mpr (c.projection_quasiIso hi hp inj e surj),
    fun x ↦ congrArg p (form_ri A t x)⟩

end CohesiveK.Bounded
