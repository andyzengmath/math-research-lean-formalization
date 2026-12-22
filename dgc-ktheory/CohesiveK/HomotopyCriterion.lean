module

public import CohesiveK.MapCone
import Mathlib.Tactic.Abel

/-!
# The coefficient test for a homotopy equivalence

Extract a homotopy inverse from the lower left corner of a contraction of
the cone. The diagonal corners give the two homotopies with opposite signs.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function LinearMap Module

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w}
  {A : Positive k ι J} {E F B : Bounded A}

/-- A homotopy inverse for this particular closed map. -/
def HasInverse (E F : Bounded A) (f : E.Space →ₗ[k] F.Space) : Prop :=
  ∃ g : F.Space →ₗ[k] E.Space, Closed F E g ∧
    HomotopicId E (g.comp f) ∧ HomotopicId F (f.comp g)

variable {f : E.Space →ₗ[k] F.Space} {t : ConeSplitting E F B}

theorem HasInverse.quasiIso (h : HasInverse E F f) (hf : Closed E F f) :
    QuasiIso E F (constant E F f) := by
  obtain ⟨g, hg, hl, hr⟩ := h
  obtain ⟨a, ha⟩ := hl.on_coefficients hg.linear
  obtain ⟨b, hb⟩ := hr.on_coefficients hf.linear
  constructor
  · rintro x hx ⟨y, hy⟩
    refine ⟨constant F E g y - a x, ?_⟩
    rw [map_sub, hg.coefficient.δ, hy, ha, hx, map_zero, add_zero, add_sub_cancel_right]
  · intro y hy
    refine ⟨constant F E g y, by rw [hg.coefficient.δ, hy, map_zero], -b y, ?_⟩
    rw [map_neg, hb, hy, map_zero, add_zero]
    abel

namespace MapCone

theorem s_degree (t : ConeSplitting E F B) {n : ℤ} {x : E.Space} (hx : x ∈ E.piece n) :
    extendMap A t.s x ∈ B.piece (n - 1) := by
  apply lift_mem (E.shift odd_one) B t.gs
  rwa [shift_piece, sub_add_cancel]

theorem p_degree (t : ConeSplitting E F B) {n : ℤ} {x : B.Space} (hx : x ∈ B.piece n) :
    extendMap A t.p x ∈ E.piece (n + 1) := by
  have h := lift_mem B (E.shift odd_one) t.gp hx
  rwa [shift_piece] at h

theorem hasInverse (c : MapCone E F B f t) (h : B.Contractible) : HasInverse E F f := by
  obtain ⟨H, hd, hl, he⟩ := h
  let g := (extendMap A t.p).comp (H.comp (extendMap A t.i))
  let a := (extendMap A t.p).comp (H.comp (extendMap A t.s))
  let b := (extendMap A t.r).comp (H.comp (extendMap A t.i))
  have gp (x : F.Space) : g x = extendMap A t.p (H (extendMap A t.i x)) := rfl
  have ap (x : E.Space) : a x = extendMap A t.p (H (extendMap A t.s x)) := rfl
  have bp (x : F.Space) : b x = extendMap A t.r (H (extendMap A t.i x)) := rfl
  refine ⟨g, ⟨?_, ?_, ?_⟩, ⟨a, ?_, ?_, ?_⟩, -b, ?_, ?_, ?_⟩
  · intro n x hx
    have h' := p_degree (E := E) (F := F) (B := B) t
      (hd _ _ (lift_mem F B t.gi hx))
    rw [show n + -1 + 1 = n + 0 by omega] at h'
    exact h'
  · intro x p
    rw [gp, gp, extendMap_linear F B, hl, extendMap_linear B E]
  · intro x
    have eq := congrArg (extendMap A t.p) (he (extendMap A t.i x))
    rw [map_add, c.total_p, c.left, form_pi, neg_add_eq_zero] at eq
    exact eq
  · intro n x hx
    have h' := p_degree (E := E) (F := F) (B := B) t
      (hd _ _ (s_degree (E := E) (F := F) (B := B) t hx))
    rw [show n - 1 + -1 + 1 = n + -1 by omega] at h'
    exact h'
  · intro x p
    rw [ap, ap, extendMap_linear E B, hl, extendMap_linear B E]
  · intro x
    have eq := congrArg (extendMap A t.p) (he (extendMap A t.s x))
    rw [map_add, c.total_p, c.right, map_sub, map_sub, form_ps, ← gp, ← ap, ← ap] at eq
    rw [LinearMap.comp_apply]
    calc
      _ = -E.total (a x) + (g (f x) - a (E.total x)) + (E.total (a x) + a (E.total x)) := by abel
      _ = _ := by rw [eq]
  · intro n x hx
    exact neg_mem (lift_mem B F t.gr (hd n _ (lift_mem F B t.gi hx)))
  · intro x p
    rw [LinearMap.neg_apply, LinearMap.neg_apply, bp, bp, extendMap_linear F B, hl,
      extendMap_linear B F, act_neg]
  · intro x
    have eq := congrArg (extendMap A t.r) (he (extendMap A t.i x))
    rw [map_add, c.total_r, c.left, form_ri, ← bp, ← gp, ← bp] at eq
    rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.neg_apply, map_neg]
    calc
      _ = F.total (b x) + f (g x) + b (F.total x) +
          (-F.total (b x) + -b (F.total x)) := by abel
      _ = _ := by rw [eq]

end MapCone

/-- Lemma 4.1 for the based point model. The inverse is for the specified
arrow, including all its positive-form terms. -/
theorem Closed.homotopy_iff (hf : Closed E F f) :
    HasInverse E F f ↔ QuasiIso E F (constant E F f) := by
  refine ⟨fun h ↦ h.quasiIso hf, fun hq ↦ ?_⟩
  obtain ⟨B, t, c⟩ := hf.mapCone
  exact c.hasInverse ((contractible_iff B).mpr (c.acyclic hf hq))

end CohesiveK.Bounded
