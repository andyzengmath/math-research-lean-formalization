module

public import CohesiveK.Quotient
public import CohesiveK.Stalk

/-!
# Generation by the degree-zero heart

Use the lowest nonzero degree. A cycle there belongs to a flat stalk since the higher
component lowers degree. If there are no cycles there, this entire piece and its image
under δ form a contractible pair. In either case the quotient has smaller dimension.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Cubic.Twist

open Function LinearMap Module

universe u

variable {k : Type u} [Field k] (A : Twist k) (n : ℤ)

/-- A nonzero bounded coefficient space has a first occupied degree. -/
theorem bottom_degree (h : Nontrivial A.V) :
    ∃ j : ℤ, A.piece j ≠ ⊥ ∧ A.piece (j - 1) = ⊥ := by
  classical
  let s := A.support.filter fun i ↦ A.piece i ≠ ⊥
  have mem (i : ℤ) : i ∈ s ↔ A.piece i ≠ ⊥ := by
    rw [Finset.mem_filter]
    exact ⟨And.right, fun hi ↦ ⟨Classical.byContradiction fun hn ↦ hi (A.bounded i hn), hi⟩⟩
  have ne : s.Nonempty := by
    by_contra he
    apply (bot_ne_top : (⊥ : Submodule k A.V) ≠ ⊤)
    apply A.spans
    intro i
    exact le_of_eq (Classical.byContradiction fun hv ↦ he ⟨i, (mem i).mpr hv⟩)
  refine ⟨s.min' ne, (mem _).mp (s.min'_mem ne), ?_⟩
  by_contra hz
  have := s.min'_le _ ((mem _).mpr hz)
  omega

theorem bottom_Y (h : A.piece (n - 1) = ⊥) (v : A.V) (hv : v ∈ A.piece n) : A.Y v = 0 := by
  have hy := A.Y_mem n v hv
  rwa [h, Submodule.mem_bot] at hy

/-- The cycles of the coefficient differential at degree n. -/
abbrev cycles := A.piece n ⊓ A.δ.ker

theorem cycles_stable (v : A.V) (hv : v ∈ A.cycles n) : A.X v ∈ A.cycles n := by
  refine ⟨A.X_mem n v hv.1, mem_ker.mpr ?_⟩
  rw [A.horizontal, mem_ker.mp hv.2, map_zero]

/-- The curvature homotopy vanishes on bottom-degree cycles. -/
abbrev bottomFlat (h : A.piece (n - 1) = ⊥) : Flat k where
  V := A.cycles n
  X := A.X.restrict (A.cycles_stable n)
  flat := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    have e := A.curvature v.val
    rw [A.bottom_Y n h _ v.property.1, mem_ker.mp v.property.2, map_zero, map_zero,
      add_zero] at e
    exact (sub_eq_zero.mp e.symm).symm

theorem cycles_strict (h : A.piece (n - 1) = ⊥) :
    Strict (stalk n (A.bottomFlat n h)) A (A.cycles n).subtype := by
  constructor
  · intro i v hv
    by_cases hi : i = n
    · subst i
      exact v.property.1
    · rw [mem_axis.mp hv hi, map_zero]
      exact zero_mem _
  · exact fun v ↦ mem_ker.mp v.property.2
  · exact fun _ ↦ rfl
  · exact fun v ↦ A.bottom_Y n h _ v.property.1

/-- Restriction to the bottom piece, possibly nonidempotent. -/
abbrev bottomOperator : Module.End k (A.piece n) := A.X.restrict (A.X_mem n)

/-- The map (v,w) ↦ v + δw from a pair of adjacent degrees. -/
def pairMap : (A.piece n × A.piece n) →ₗ[k] A.V :=
  (A.piece n).subtype.coprod (A.δ.comp (A.piece n).subtype)

theorem pairMap_injective (h : A.cycles n = ⊥) : Injective (A.pairMap n) := by
  have trivial (v : A.piece n) (hv : A.δ v.val = 0) : v = 0 := by
    have hz : v.val ∈ A.cycles n := ⟨v.property, mem_ker.mpr hv⟩
    rw [h, Submodule.mem_bot] at hz
    exact Subtype.ext hz
  rw [injective_iff_map_eq_zero]
  rintro ⟨v, w⟩ e
  change v.val + A.δ w.val = 0 at e
  have hv := congrArg A.δ e
  rw [map_add, A.δ_sq, add_zero, map_zero] at hv
  rw [trivial v hv, Submodule.coe_zero, zero_add] at e
  exact Prod.ext (trivial v hv) (trivial w e)

theorem pairMap_strict (h : A.piece (n - 1) = ⊥) :
    Strict (disk n (A.bottomOperator n)) A (A.pairMap n) := by
  constructor
  · rintro i ⟨v, w⟩ hvw
    change v.val + A.δ w.val ∈ A.piece i
    apply add_mem
    · by_cases hi : i = n
      · subst i
        exact v.property
      · rw [show v = 0 from mem_axis.mp hvw.1 hi]
        exact zero_mem _
    · by_cases hi : i = n + 1
      · subst i
        exact A.δ_mem n _ w.property
      · rw [show w = 0 from mem_axis.mp hvw.2 hi, Submodule.coe_zero, map_zero]
        exact zero_mem _
  · rintro ⟨v, w⟩
    change A.δ (v.val + A.δ w.val) = 0 + A.δ v.val
    rw [map_add, A.δ_sq, zero_add, add_zero]
  · rintro ⟨v, w⟩
    change A.X (v.val + A.δ w.val) = A.X v.val + A.δ (A.X w.val)
    rw [map_add, A.horizontal]
  · rintro ⟨v, w⟩
    change A.Y (v.val + A.δ w.val) = A.X w.val - A.X (A.X w.val) + A.δ 0
    have e := A.curvature w.val
    rw [A.bottom_Y n h _ w.property, map_zero, zero_add] at e
    rw [map_add, A.bottom_Y n h _ v.property, zero_add, e, map_zero, add_zero]

/-- Every stalk class lies in the image of the unshifted inclusion. -/
theorem stalk_generated (n : ℤ) (B : Flat k) : cls (stalk n B) ∈ (inclusion k).range := by
  rw [stalk_class]
  have h : inclusion k (Flat.cls B) ∈ (inclusion k).range := ⟨_, rfl⟩
  split
  · exact h
  · exact (inclusion k).range.neg_mem h

/-- Generation is by induction on the total coefficient dimension. Neither the dimension
of the lowest piece nor the ranks of the three components are fixed. -/
theorem generated : cls A ∈ (inclusion k).range := by
  suffices ∀ r : ℕ, ∀ B : Twist k, finrank k B.V = r → cls B ∈ (inclusion k).range from
    this _ A rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro B hr
    by_cases zero : finrank k B.V = 0
    · have := finrank_zero_iff.mp zero
      have h : B.Acyclic := fun v _ ↦ ⟨0, Subsingleton.elim _ _⟩
      rw [h.vanish]
      exact (inclusion k).range.zero_mem
    have peel (C : Twist k) (hc : Nontrivial C.V) (mem : cls C ∈ (inclusion k).range)
        (f : C.V →ₗ[k] B.V) (hf : Strict C B f) (hi : Injective f) :
        cls B ∈ (inclusion k).range := by
      have seq := cokernel_exact hf hi
      have smaller : finrank k (cokernel f hf).V < r := by
        rw [← hr, seq.dim]
        exact Nat.lt_add_of_pos_left (finrank_pos_iff.mpr hc)
      rw [seq.add]
      exact (inclusion k).range.add_mem mem (ih _ smaller _ rfl)
    obtain ⟨j, hj, prev⟩ := B.bottom_degree (finrank_pos_iff.mp (Nat.pos_of_ne_zero zero))
    by_cases cycles_zero : B.cycles j = ⊥
    · have : Nontrivial (B.piece j) := Submodule.nontrivial_iff_ne_bot.mpr hj
      have mem : cls (disk j (B.bottomOperator j)) ∈ (inclusion k).range := by
        rw [(disk_acyclic _ _).vanish]
        exact (inclusion k).range.zero_mem
      exact peel _ inferInstance mem _ (B.pairMap_strict j prev) (B.pairMap_injective j cycles_zero)
    · exact peel _ (Submodule.nontrivial_iff_ne_bot.mpr cycles_zero) (stalk_generated _ _)
        _ (B.cycles_strict j prev) (B.cycles j).subtype_injective

/-- Degree-zero objects generate the whole group, including virtual sums. -/
theorem inclusion_surjective (k : Type u) [Field k] : Surjective (inclusion k) := by
  have h : QuotientAddGroup.mk' (inclusion k).range = 0 := by
    apply (relations k).hom_ext
    intro B
    exact (QuotientAddGroup.eq_zero_iff _).mpr B.generated
  intro z
  exact (QuotientAddGroup.eq_zero_iff z).mp (DFunLike.congr_fun h z)

end CohesiveK.Cubic.Twist
