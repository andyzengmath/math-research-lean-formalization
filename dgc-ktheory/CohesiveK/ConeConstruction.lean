module

public import CohesiveK.Cone
public import CohesiveK.Homotopy

import Mathlib.Tactic.Abel

/-!
# Existence of the full cone

A closed map C[−1] → A gives a flat differential on the graded direct sum A ⊕ C.
We use the normal form theorem to recover all three coefficient operators of this
differential. No condition is imposed on the higher form components of the map.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Cubic.Twist

open Function LinearMap Module

universe u

variable {k : Type u} [Field k] {A B C : Twist k}

/-- The shift C[−1], so that a vector of degree i in C has degree i + 1 here. -/
abbrev desuspend (C : Twist k) : Twist k where
  V := C.V
  piece i := C.piece (i - 1)
  support := C.support.image (· + 1)
  bounded i hi := C.bounded _ fun h ↦ hi (Finset.mem_image.mpr ⟨_, h, sub_add_cancel _ _⟩)
  spans p hp := C.spans p fun i ↦ by simpa using hp (i + 1)
  proj i := C.proj (i - 1)
  proj_on i j v hv := by rw [C.proj_on _ _ v hv]; simp
  sign := -C.sign
  sign_on i v hv := by
    rw [LinearMap.neg_apply, C.sign_on _ _ hv]
    have h := sign_succ k (i - 1)
    rw [sub_add_cancel] at h
    rw [h, neg_smul]
  δ := -C.δ
  X := C.X
  Y := -C.Y
  δ_mem i v hv := by
    rw [add_sub_cancel_right, LinearMap.neg_apply]
    exact neg_mem (by simpa using C.δ_mem _ v hv)
  X_mem _ v hv := C.X_mem _ v hv
  Y_mem _ v hv := neg_mem (C.Y_mem _ v hv)
  δ_sq v := by simp [C.δ_sq]
  horizontal v := by simp [C.horizontal]
  curvature v := by simpa using C.curvature v

theorem desuspend_total (C : Twist k) (v : Forms C.V) :
    C.desuspend.total v = -C.total v := by
  ext <;> simp [total, desuspend] <;> abel

theorem desuspend_degree (C : Twist k) (j : ℤ) (v : Forms C.V) :
    C.desuspend.InDegree j v ↔ C.InDegree (j - 1) v := by
  simp only [InDegree, desuspend, show j - 2 - 1 = j - 1 - 2 by omega]

/-- The sign in the shift is exactly the sign in the Hom differential. -/
theorem closedOne_iff (f : Forms C.V →ₗ[k] Forms A.V) :
    ClosedOne C A f ↔ Closed C.desuspend A f := by
  constructor
  · rintro ⟨deg, lin, hf⟩
    refine ⟨?_, lin, ?_⟩
    · intro j v hv
      simpa using deg _ _ ((C.desuspend_degree _ _).mp hv)
    · intro v
      rw [desuspend_total, map_neg]
      exact eq_neg_of_add_eq_zero_left (hf v)
  · rintro ⟨deg, lin, hf⟩
    refine ⟨?_, lin, ?_⟩
    · intro j v hv
      have h : C.desuspend.InDegree (j + 1) v :=
        (C.desuspend_degree _ _).mpr (by simpa using hv)
      simpa using deg _ _ h
    · intro v
      rw [hf, desuspend_total, map_neg, neg_add_cancel]

/-- The direct sum with its diagonal differential. -/
abbrev sumTwist (A C : Twist k) : Twist k where
  V := A.V × C.V
  piece i := (A.piece i).prod (C.piece i)
  support := A.support ∪ C.support
  bounded i hi := by
    simp only [Finset.mem_union, not_or] at hi
    simp [A.bounded i hi.1, C.bounded i hi.2]
  spans p hp := by
    have first := A.spans (p.comap (inl k A.V C.V)) fun i v hv ↦ hp i ⟨hv, zero_mem _⟩
    have second := C.spans (p.comap (inr k A.V C.V)) fun i v hv ↦ hp i ⟨zero_mem _, hv⟩
    apply Submodule.eq_top_iff'.mpr
    rintro ⟨v, w⟩
    have hv : (v, (0 : C.V)) ∈ p := Submodule.eq_top_iff'.mp first v
    have hw : ((0 : A.V), w) ∈ p := Submodule.eq_top_iff'.mp second w
    simpa using add_mem hv hw
  proj i := (A.proj i).prodMap (C.proj i)
  proj_on i j v hv := by
    rw [prodMap_apply, A.proj_on _ _ _ hv.1, C.proj_on _ _ _ hv.2]
    split <;> rfl
  sign := A.sign.prodMap C.sign
  sign_on i v hv := by
    apply Prod.ext
    · exact A.sign_on _ _ hv.1
    · exact C.sign_on _ _ hv.2
  δ := A.δ.prodMap C.δ
  X := A.X.prodMap C.X
  Y := A.Y.prodMap C.Y
  δ_mem i _ hv := ⟨A.δ_mem i _ hv.1, C.δ_mem i _ hv.2⟩
  X_mem i _ hv := ⟨A.X_mem i _ hv.1, C.X_mem i _ hv.2⟩
  Y_mem i _ hv := ⟨A.Y_mem i _ hv.1, C.Y_mem i _ hv.2⟩
  δ_sq v := Prod.ext (A.δ_sq v.1) (C.δ_sq v.2)
  horizontal v := Prod.ext (A.horizontal v.1) (C.horizontal v.2)
  curvature v := Prod.ext (A.curvature v.1) (C.curvature v.2)

/-- The canonical graded coordinates on a direct sum. -/
def sumSplitting (A C : Twist k) : Splitting A (sumTwist A C) C where
  i := inl k A.V C.V
  r := fst k A.V C.V
  s := inr k A.V C.V
  p := snd k A.V C.V
  gi j v hv := by rw [add_zero]; exact ⟨hv, zero_mem _⟩
  gr j v hv := by rw [add_zero]; exact hv.1
  gs j v hv := by rw [add_zero]; exact ⟨zero_mem _, hv⟩
  gp j v hv := by rw [add_zero]; exact hv.2
  ri _ := rfl
  rs _ := rfl
  pi _ := rfl
  ps _ := rfl
  decompose v := by ext <;> simp

namespace Splitting

variable (t : Splitting A B C) (f : Forms C.V →ₗ[k] Forms A.V)

/-- The upper triangular differential in the given graded coordinates. -/
def block : Module.End k (Forms B.V) :=
  (liftMap t.i).comp (A.total.comp (liftMap t.r) + f.comp (liftMap t.p)) +
    (liftMap t.s).comp (C.total.comp (liftMap t.p))

theorem block_left (v : Forms A.V) :
    t.block f (liftMap t.i v) = liftMap t.i (A.total v) := by
  simp [block, t.lift_ri, t.lift_pi]

theorem block_right (v : Forms C.V) :
    t.block f (liftMap t.s v) = liftMap t.i (f v) + liftMap t.s (C.total v) := by
  simp [block, t.lift_rs, t.lift_ps]

variable {f}

theorem block_derivation (hf : RightLinear f) (v : Forms B.V) (a : Forms k) :
    t.block f (act v a) = act (t.block f v) a + act (B.formSign v) (d a) := by
  have ei (u : Forms A.V) : B.formSign (liftMap t.i u) = liftMap t.i (A.formSign u) := by
    simpa using t.gi.lift_sign u
  have es (u : Forms C.V) : B.formSign (liftMap t.s u) = liftMap t.s (C.formSign u) := by
    simpa using t.gs.lift_sign u
  have addSign (x y : Forms B.V) : B.formSign (x + y) = B.formSign x + B.formSign y := by
    ext <;> simp [formSign]
    abel
  rw [← t.lift_decompose v, act_add, map_add, map_add, addSign, ei, es,
    ← lift_right t.i, ← lift_right t.s, block_left, block_right, block_left, block_right,
    signed_rule, signed_rule, hf]
  simp only [map_add, lift_right _ _ _, act_add]
  abel

theorem block_differential (hf : ClosedOne C A f) : B.Differential (t.block f) := by
  refine ⟨?_, t.block_derivation hf.2.1, ?_⟩
  · intro j v hv
    have r := t.gr.preserves_total hv
    have p := t.gp.preserves_total hv
    exact (t.gi.preserves_total ((A.total_degree _ _ r).add (hf.1 _ _ p))).add
      (t.gs.preserves_total (C.total_degree _ _ p))
  · intro v
    rw [← t.lift_decompose v, map_add, block_left, block_right, map_add, map_add, block_left,
      block_left, block_right, A.total_sq, C.total_sq, map_zero, map_zero, zero_add, add_zero,
      ← map_add, hf.2.2, map_zero]

end Splitting

/-- Every closed off-diagonal entry is realized by an actual twist. -/
theorem ClosedOne.exists_cone {f : Forms C.V →ₗ[k] Forms A.V} (h : ClosedOne C A f) :
    ∃ (B : Twist k) (t : Splitting A B C),
      (∀ v, B.total (liftMap t.i v) = liftMap t.i (A.total v)) ∧
      ∀ w, B.total (liftMap t.s w) = liftMap t.i (f w) + liftMap t.s (C.total w) := by
  let t := sumSplitting A C
  have hd := t.block_differential h
  let B := hd.recover
  let split : Splitting A B C :=
    ⟨t.i, t.r, t.s, t.p, t.gi, t.gr, t.gs, t.gp, t.ri, t.rs, t.pi, t.ps, t.decompose⟩
  have D : B.total = t.block f := hd.recover_total
  refine ⟨B, split, ?_, ?_⟩
  · intro v
    rw [D]
    exact t.block_left f v
  · intro w
    rw [D]
    exact t.block_right f w

end CohesiveK.Cubic.Twist

