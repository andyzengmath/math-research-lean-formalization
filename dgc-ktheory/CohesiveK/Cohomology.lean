module

public import CohesiveK.Bottom
public import CohesiveK.Euler
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Tactic.Abel

/-!
# The two coefficient sequences of Section 4

Form cycles, boundaries and cohomology with their induced normalized operators.
The boundary terms cancel in the alternating sum, including in negative degrees.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w} {A : Positive k ι J}
  (E : Bounded A) (n : ℤ)

/-- Cycles with the restricted one-form operators. -/
abbrev cycles : Rep.Systems k ι := Rep.system (E.cycleX n)

/-- Boundaries as a subspace of cycles. -/
def boundaries : Submodule k (E.M.cycles n) :=
  E.M.δ.range.comap (E.M.cycles n).subtype

theorem boundaries_stable : (E.cycles n).Stable (E.boundaries n) := by
  intro a x hx
  obtain ⟨y, hy⟩ := hx
  refine ⟨E.X a y, ?_⟩
  change E.M.δ (E.X a y) = E.X a x.val
  rw [E.horizontal, show E.M.δ y = x.val from hy]

abbrev boundaryRep : Rep.Systems k ι :=
  (E.cycles n).sub (E.boundaries n) (E.boundaries_stable n)

/-- The action on the actual quotient Zⁿ/Bⁿ. -/
abbrev cohomology : Rep.Systems k ι :=
  (E.cycles n).factor (E.boundaries n) (E.boundaries_stable n)

theorem cohomology_exact :
    Rep.ShortExact (E.boundaryRep n) (E.cycles n) (E.cohomology n) :=
  ⟨(E.boundaries n).subtype, (E.boundaries n).mkQ,
    Rep.sub_hom (E.boundaries_stable n), Rep.factor_hom (E.boundaries_stable n),
    (E.boundaries n).subtype_injective,
    LinearMap.exact_iff.mpr (by rw [Submodule.ker_mkQ, Submodule.range_subtype]),
    (E.boundaries n).mkQ_surjective⟩

/-- The nth differential with codomain restricted to Bⁿ⁺¹. -/
def toBoundary : E.M.piece n →ₗ[k] (E.boundaryRep (n + 1)).V :=
  ((E.M.δ.comp (E.M.piece n).subtype).codRestrict (E.M.cycles (n + 1))
    (fun x ↦ ⟨E.M.δ_mem n _ x.property, E.M.δ_sq _⟩)).codRestrict (E.boundaries (n + 1))
      (fun x ↦ ⟨x.val, rfl⟩)

theorem cycles_exact :
    Rep.ShortExact (E.cycles n) (E.term n) (E.boundaryRep (n + 1)) := by
  let i := Submodule.inclusion (show E.M.cycles n ≤ E.M.piece n from inf_le_left)
  refine ⟨i, E.toBoundary n, fun _ _ ↦ rfl,
    fun a x ↦ Subtype.ext (Subtype.ext (E.horizontal a x.val).symm),
    Submodule.inclusion_injective _, ?_, ?_⟩
  · intro x
    constructor
    · intro h
      have hz : E.M.δ x.val = 0 := congrArg Subtype.val (congrArg Subtype.val h)
      exact ⟨⟨x.val, x.property, hz⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext (Subtype.ext (mem_ker.mp y.property.2))
  · intro y
    obtain ⟨z, hz⟩ := y.property
    refine ⟨⟨_, (E.M.projection n).map_mem z⟩, Subtype.ext (Subtype.ext ?_)⟩
    change E.M.δ (E.M.proj n z) = y.val.val
    rw [Cubic.Twist.δ_proj, show E.M.δ z = y.val.val from hz]
    exact (E.M.projection _).map_id _ y.val.property.1

theorem cycles_zero (h : n ∉ E.M.support) : finrank k (E.cycles n).V = 0 := by
  apply Submodule.finrank_eq_zero.mpr
  rw [Cubic.Twist.cycles, E.M.bounded n h, bot_inf_eq]

theorem boundary_zero (h : n ∉ E.M.support) : Rep.cls (E.boundaryRep n) = 0 := by
  have := (E.cohomology_exact n).dim
  have := E.cycles_zero n h
  apply Rep.cls_zero
  omega

theorem cohomology_zero (h : n ∉ E.M.support) : finrank k (E.cohomology n).V = 0 := by
  have := (E.cohomology_exact n).dim
  have := E.cycles_zero n h
  omega

theorem boundary_finite :
    HasFiniteSupport fun n ↦ signed n (Rep.cls (E.boundaryRep n)) := by
  apply E.M.support.finite_toSet.subset
  intro n hn
  by_contra h
  apply hn
  change signed n (Rep.cls (E.boundaryRep n)) = 0
  rw [E.boundary_zero n h, signed_zero]

theorem signed_cohomology :
    signed n (Rep.cls (E.cohomology n)) =
      signed n (Rep.cls (E.term n)) - signed n (Rep.cls (E.boundaryRep n)) +
        signed (n + 1) (Rep.cls (E.boundaryRep (n + 1))) := by
  rw [(E.cycles_exact n).add, (E.cohomology_exact n).add, signed_add, signed_add, signed_succ]
  abel

/-- Euler characteristic can be computed on cohomology as an integral
combination of simultaneous operator systems. -/
theorem euler_cohomology :
    E.euler = ∑ᶠ n, signed n (Rep.cls (E.cohomology n)) := by
  let b := fun n ↦ signed n (Rep.cls (E.boundaryRep n))
  have hs : HasFiniteSupport (fun n ↦ b (n + 1)) :=
    HasFiniteSupport.comp_of_injective (Equiv.addRight 1).injective E.boundary_finite
  have ht : HasFiniteSupport (fun n ↦ signed n (Rep.cls (E.term n)) - b n) :=
    E.term_finite.sub E.boundary_finite
  rw [finsum_congr E.signed_cohomology, finsum_add_distrib ht hs,
    finsum_sub_distrib E.term_finite E.boundary_finite]
  change E.euler = E.euler - (∑ᶠ n, b n) + ∑ᶠ n, b (Equiv.addRight 1 n)
  rw [finsum_comp_equiv, sub_add_cancel]

theorem acyclic_zero (h : E.M.Acyclic) : Rep.cls (E.cohomology n) = 0 := by
  have all : E.boundaries n = ⊤ := Submodule.eq_top_iff'.mpr fun x ↦ h x.val (mem_ker.mp x.2.2)
  have hz : Subsingleton (E.cohomology n).V := by
    change Subsingleton (↥(E.M.cycles n) ⧸ E.boundaries n)
    rw [all]
    infer_instance
  exact Rep.cls_zero (finrank_zero_iff.mpr hz)

theorem acyclic_euler (h : E.M.Acyclic) : E.euler = 0 := by
  rw [E.euler_cohomology]
  simp [E.acyclic_zero _ h]

/-- The invariant on the strict presentation. -/
def detect (A : Positive k ι J) : K₀ A →+ Ambient k ι :=
  (relations A).descend euler (fun _ _ _ h ↦ ShortExact.euler_add h)
    (fun E h ↦ E.acyclic_euler h)

@[simp] theorem detect_cls : detect A (cls E) = E.euler :=
  (relations A).descend_cls _ _ _ _

end CohesiveK.Bounded
