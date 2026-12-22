module

public import CohesiveK.Heart
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Tactic.Ring

/-!
# The algebra of flatness relations and its simple modules

For the cubic example the presentation of Proposition 5.2 has one generator. We check its
universal property for possibly noncommutative targets, the evaluation isomorphism and the
classification of the simple objects of the exact heart.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Cubic

open Polynomial Function Module

universe u

variable {k : Type u} [Field k]

/-- The one-generator algebra in Example 5.3. -/
abbrev U (k : Type*) [Field k] := k[X] ⧸ Ideal.span ({X ^ 2 - X} : Set k[X])

/-- The universal idempotent. -/
def t (k : Type*) [Field k] : U k := Ideal.Quotient.mkₐ k _ X

theorem t_idempotent (k : Type*) [Field k] : IsIdempotentElem (t k) := by
  let f : k[X] →ₐ[k] U k := Ideal.Quotient.mkₐ k _
  have h : f (X ^ 2 - X) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  change f X * f X = f X
  simpa [sq, sub_eq_zero] using h

/-- Evaluation at an idempotent factors through the algebra of relations. -/
def evaluate (k : Type u) [Field k] {R : Type*} [Ring R] [Algebra k R]
    (a : R) (ha : IsIdempotentElem a) : U k →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ (aeval a) fun p hp ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    simp [sq, ha.eq]

/-- Algebra homomorphisms out of U classify idempotent elements. -/
def representations (k : Type u) [Field k] (R : Type*) [Ring R] [Algebra k R] :
    (U k →ₐ[k] R) ≃ {a : R // IsIdempotentElem a} where
  toFun f := ⟨f (t k), by rw [isIdempotentElem_iff, ← map_mul, (t_idempotent k).eq]⟩
  invFun a := evaluate k a.val a.property
  left_inv f := by
    apply Ideal.Quotient.algHom_ext k
    apply Polynomial.algHom_ext
    exact aeval_X _
  right_inv a := Subtype.ext (aeval_X _)

/-- All flat connections in coefficient degree zero arise from representations of U. -/
def connectionEquiv (k V : Type*) [Field k] [AddCommGroup V] [Module k V] :
    (U k →ₐ[k] Module.End k V) ≃
      {D : Module.End k (Forms V) // IsConnection D ∧ D * D = 0} :=
  (representations k (Module.End k V)).trans (flatEquiv k V)

/-- Evaluation at the two roots, in the same order as the two simple classes. -/
def pairEval (k : Type*) [Field k] : k[X] →ₐ[k] k × k :=
  (aeval (0 : k)).prod (aeval (1 : k))

theorem pairEval_apply (p : k[X]) : pairEval k p = (p.eval 0, p.eval 1) := by
  simp [pairEval]

theorem pairEval_surjective (k : Type*) [Field k] : Surjective (pairEval k) := by
  rintro ⟨a, b⟩
  refine ⟨C a + C (b - a) * X, ?_⟩
  simp [pairEval_apply]

theorem pairEval_ker (k : Type*) [Field k] :
    Ideal.span ({X ^ 2 - X} : Set k[X]) = RingHom.ker (pairEval k).toRingHom := by
  ext p
  rw [Ideal.mem_span_singleton, RingHom.mem_ker]
  change _ ↔ pairEval k p = 0
  rw [pairEval_apply, Prod.mk_eq_zero]
  constructor
  · rintro ⟨q, rfl⟩
    simp
  · rintro ⟨h₀, h₁⟩
    have h : X ∣ p := by
      simpa using (dvd_iff_isRoot.mpr (IsRoot.def.mpr h₀))
    obtain ⟨q, rfl⟩ := h
    have hq : q.eval 1 = 0 := by simpa using h₁
    have h' : X - 1 ∣ q := by
      simpa using (dvd_iff_isRoot.mpr (IsRoot.def.mpr hq))
    rw [show (X ^ 2 - X : k[X]) = X * (X - 1) by ring]
    exact mul_dvd_mul_left _ h'

/-- Chinese remainder decomposition of the algebra of flatness relations. -/
def algebraEquiv (k : Type*) [Field k] : U k ≃ₐ[k] k × k :=
  (Ideal.quotientEquivAlgOfEq k (pairEval_ker k)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := pairEval k) (pairEval_surjective k))

theorem algebraEquiv_mk (p : k[X]) :
    algebraEquiv k (Ideal.Quotient.mk _ p) = (p.eval 0, p.eval 1) :=
  pairEval_apply p

theorem algebraEquiv_t (k : Type*) [Field k] : algebraEquiv k (t k) = (0, 1) := by
  exact (algebraEquiv_mk (X : k[X])).trans (by simp)

/-- A normal form for elements of U, by interpolation at the two roots. -/
theorem normal_form (a : U k) : ∃ c d : k, a = algebraMap k (U k) c + d • t k := by
  refine ⟨(algebraEquiv k a).1, (algebraEquiv k a).2 - (algebraEquiv k a).1, ?_⟩
  apply (algebraEquiv k).injective
  ext <;> simp [algebraEquiv_t]

/-- Commuting with the connection is equivalent to intertwining the full U-action. -/
theorem intertwining {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
    (ρ : U k →ₐ[k] Module.End k V) (σ : U k →ₐ[k] Module.End k W) (f : V →ₗ[k] W) :
    (∀ v, σ (t k) (f v) = f (ρ (t k) v)) ↔ ∀ a v, σ a (f v) = f (ρ a v) := by
  refine ⟨?_, fun h ↦ h (t k)⟩
  intro h a v
  obtain ⟨c, d, rfl⟩ := normal_form a
  simp [Algebra.algebraMap_eq_smul_one, h]

namespace Flat

open Submodule LinearMap

/-- A nonzero connection with no proper nonzero invariant subspace. -/
def Simple (A : Flat k) : Prop :=
  Nontrivial A.V ∧ ∀ S : Submodule k A.V, (∀ v ∈ S, A.X v ∈ S) → S = ⊥ ∨ S = ⊤

theorem Simple.scalar_action {A : Flat k} (h : Simple A) : A.X = 0 ∨ A.X = 1 := by
  rcases h.2 A.X.ker (fun v hv ↦ by rw [mem_ker.mp hv]; exact zero_mem _) with hk | hk
  · right
    exact LinearMap.ext fun v ↦ (ker_eq_bot.mp hk) (DFunLike.congr_fun A.flat.eq v)
  · exact Or.inl (ker_eq_top.mp hk)

/-- Simplicity is equivalent to dimension one. -/
theorem simple_iff (A : Flat k) : Simple A ↔ finrank k A.V = 1 := by
  constructor
  · intro h
    have := h.1
    obtain ⟨v, hv⟩ := exists_ne (0 : A.V)
    rw [finrank_eq_one_iff_of_ne_zero v hv]
    apply (h.2 (k ∙ v) ?_).resolve_left
    · exact fun he ↦ hv (span_singleton_eq_bot.mp he)
    · intro w hw
      rcases h.scalar_action with hz | ho
      · simp [hz]
      · simpa [ho] using hw
  · intro h
    refine ⟨nontrivial_of_finrank_pos (by rw [h]; decide), fun S _ ↦ ?_⟩
    by_cases hs : S = ⊥
    · exact Or.inl hs
    obtain ⟨v, hv, hn⟩ := exists_mem_ne_zero_of_ne_bot hs
    have top := (finrank_eq_one_iff_of_ne_zero v hn).mp h
    exact Or.inr <| top_unique (top ▸ (span_singleton_le_iff_mem v S).mpr hv)

/-- Every simple object is horizontally isomorphic to one of the two lines. -/
theorem Simple.iso_line {A : Flat k} (h : Simple A) :
    ∃ b, ∃ e : A.V ≃ₗ[k] (line k b).V, Horizontal A (line k b) e.toLinearMap := by
  let e : A.V ≃ₗ[k] k := LinearEquiv.ofFinrankEq _ _ ((simple_iff A).mp h |>.trans
    (finrank_self k).symm)
  rcases h.scalar_action with hz | ho
  · exact ⟨false, e, fun v ↦ by simp [line, scalar, hz]⟩
  · exact ⟨true, e, fun v ↦ by simp [line, scalar, ho]⟩

theorem simple_line (b : Bool) : Simple (line k b) := (simple_iff _).mpr (finrank_self k)

/-- No horizontal isomorphism can exchange the two different actions. -/
theorem distinct_lines (e : k ≃ₗ[k] k) :
    ¬ Horizontal (line k false) (line k true) e.toLinearMap := by
  intro h
  have h₁ : e 1 = e 0 := h 1
  exact one_ne_zero (e.injective h₁)

end Flat

end CohesiveK.Cubic
