module

public import CohesiveK.Shifted
public import CohesiveK.Unconstrained

/-!
# Euler classes in the group of arbitrary one-form operators

The one-form operators commute with the coefficient differential. Thus they
preserve cycles and boundaries, even before using the degree-two flatness equation.
Every coefficient degree has a class in the exact group of all simultaneous operators.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function LinearMap Module

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w} {A : Positive k ι J}
  {E F G : Bounded A}

abbrev Ambient (k : Type u) [Field k] (ι : Type v) :=
  Rep.K₀ (∅ : Set (FreeAlgebra k ι))

/-- All normalized one-form operators on the nth coefficient space. -/
abbrev term (E : Bounded A) (n : ℤ) : Rep.Systems k ι :=
  Rep.system fun a ↦ (E.X a).restrict (E.X_mem a n)

/-- A strict map on one homogeneous piece. -/
abbrev onTerm {f : E.V →ₗ[k] F.V} (h : Strict E F f) (n : ℤ) :
    E.M.piece n →ₗ[k] F.M.piece n :=
  f.restrict (h.chain.graded n)

theorem term_exact (h : ShortExact E F G) (n : ℤ) :
    Rep.ShortExact (E.term n) (F.term n) (G.term n) := by
  obtain ⟨i, p, hi, hp, inj, he, surj⟩ := h
  refine ⟨onTerm hi n, onTerm hp n, fun a x ↦ Subtype.ext (hi.X a x.val),
    fun a x ↦ Subtype.ext (hp.X a x.val),
    fun _ _ h ↦ Subtype.ext (inj (congrArg Subtype.val h)), ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (he x.val).mp (congrArg Subtype.val hx)
      refine ⟨⟨_, (E.M.projection n).map_mem y⟩, Subtype.ext ?_⟩
      change i (E.M.proj n y) = x.val
      rw [← hi.chain.proj, hy]
      exact (F.M.projection n).map_id _ x.property
    · rintro ⟨y, rfl⟩
      exact Subtype.ext (he.apply_apply_eq_zero y.val)
  · intro z
    obtain ⟨y, hy⟩ := surj z.val
    refine ⟨⟨_, (F.M.projection n).map_mem y⟩, Subtype.ext ?_⟩
    change p (F.M.proj n y) = z.val
    rw [← hp.chain.proj, hy]
    exact (G.M.projection n).map_id _ z.property

/-- A signed summand of an alternating sum. -/
def signed {L : Type*} [AddCommGroup L] (n : ℤ) (x : L) : L :=
  if Even n then x else -x

theorem signed_add {L : Type*} [AddCommGroup L] (n : ℤ) (x y : L) :
    signed n (x + y) = signed n x + signed n y := by
  unfold signed
  split <;> simp [add_comm]

theorem signed_succ {L : Type*} [AddCommGroup L] (n : ℤ) (x : L) :
    signed (n + 1) x = -signed n x := by
  by_cases h : Even n <;> simp [signed, h]

@[simp] theorem signed_zero {L : Type*} [AddCommGroup L] (n : ℤ) :
    signed n (0 : L) = 0 := by simp [signed]

theorem signed_map {L N : Type*} [AddCommGroup L] [AddCommGroup N] (f : L →+ N)
    (n : ℤ) (x : L) : f (signed n x) = signed n (f x) := by
  unfold signed
  split <;> simp

theorem term_zero (E : Bounded A) (n : ℤ) (h : n ∉ E.M.support) :
    Rep.cls (E.term n) = 0 :=
  Rep.cls_zero (Submodule.finrank_eq_zero.mpr (E.M.bounded n h))

theorem term_finite (E : Bounded A) :
    HasFiniteSupport fun n ↦ signed n (Rep.cls (E.term n)) := by
  apply E.M.support.finite_toSet.subset
  intro n hn
  by_contra h
  apply hn
  change signed n (Rep.cls (E.term n)) = 0
  rw [E.term_zero n h, signed_zero]

/-- Euler characteristic of the coefficient representations. -/
def euler (E : Bounded A) : Ambient k ι := ∑ᶠ n, signed n (Rep.cls (E.term n))

theorem ShortExact.euler_add (h : ShortExact E F G) : F.euler = E.euler + G.euler := by
  unfold euler
  rw [← finsum_add_distrib E.term_finite G.term_finite]
  apply congrArg finsum
  funext n
  rw [(term_exact h n).add, signed_add]

/-- A stalk contributes the same class with the shift sign and the relations forgotten. -/
theorem euler_stalk [Fintype ι] (n : ℤ) (M : A.Heart) :
    (stalk n M).euler = signed n (Rep.cls M.underlying) := by
  unfold euler
  rw [finsum_eq_single _ n]
  · apply congrArg (signed n)
    apply Rep.Iso.cls_eq
    let i : ((stalk n M).term n).V →ₗ[k] M.V := ((stalk n M).M.piece n).subtype
    have hi : Rep.Hom ((stalk n M).term n) M.underlying i :=
      fun a x ↦ (stalk_X n M a x.val).symm
    exact hi.iso_of_bijective ⟨Submodule.subtype_injective _,
      fun x ↦ ⟨⟨x, Cubic.Twist.mem_axis.mpr (fun h ↦ (h rfl).elim)⟩, rfl⟩⟩
  · intro i hi
    rw [term_zero _ _ (show i ∉ ({n} : Finset ℤ) by simpa using hi), signed_zero]

end CohesiveK.Bounded
