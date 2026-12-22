module

public import CohesiveK.Disks
public import CohesiveK.Restriction

/-!
# Generation by flat connections for general point algebras

Peel off the cycles at the first occupied degree. If that kernel vanishes,
the entire bottom term and its differential form a coefficient-acyclic
subobject. Higher forms of arbitrary degree are allowed in both cases.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function LinearMap Module

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w}
  {A : Positive k ι J} (E : Bounded A) (n : ℤ)

/-- No occupied degree lies below n. -/
def Above : Prop := ∀ i : ℤ, i < n → E.M.piece i = ⊥

theorem first_degree (h : Nontrivial E.V) :
    ∃ i, E.M.piece i ≠ ⊥ ∧ E.Above i := by
  classical
  let s := E.M.support.filter fun i ↦ E.M.piece i ≠ ⊥
  have mem (j) : j ∈ s ↔ E.M.piece j ≠ ⊥ := by
    rw [Finset.mem_filter]
    exact ⟨And.right, fun hj ↦ ⟨Classical.byContradiction fun hn ↦ hj (E.M.bounded _ hn), hj⟩⟩
  obtain ⟨j, hj, _⟩ := E.M.bottom_degree h
  have ne : s.Nonempty := ⟨j, (mem j).mpr hj⟩
  exact ⟨_, (mem _).mp (s.min'_mem ne), fun i hi ↦
    Classical.byContradiction fun hn ↦ hi.not_ge (s.min'_le _ ((mem i).mpr hn))⟩

theorem bottom_higher (h : E.Above n) (j : J) (x : E.V) (hx : x ∈ E.M.piece n) :
    A.component (.inr j) (E.θ x) = 0 := by
  have e := E.degree (.inr j) n x hx
  have l : n - (A.drop (.inr j) : ℤ) < n := by
    simp only [Positive.drop, dropBy]
    omega
  rwa [h _ l, Submodule.mem_bot] at e

theorem cycles_stable (a : ι) (x : E.V) (hx : x ∈ E.M.cycles n) :
    E.X a x ∈ E.M.cycles n := by
  refine ⟨E.X_mem a n x hx.1, mem_ker.mpr ?_⟩
  rw [E.horizontal, mem_ker.mp hx.2, map_zero]

abbrev cycleX (a : ι) : Module.End k (E.M.cycles n) :=
  (E.X a).restrict (E.cycles_stable n a)

theorem cycle_chain :
    Cubic.Twist.Strict (stalkComplex (k := k) n (E.M.cycles n)).val E.M
      (E.M.cycles n).subtype := by
  apply chain (C := stalkComplex n (E.M.cycles n)) (D := E.C)
  · intro i v hv
    by_cases e : i = n
    · subst i
      exact v.property.1
    · rw [Cubic.Twist.mem_axis.mp hv e, map_zero]
      exact zero_mem _
  · exact fun x ↦ mem_ker.mp x.property.2

variable [Fintype ι]

/-- On the bottom cycles only the one-form component remains. -/
theorem cycle_forms (h : E.Above n) (x : E.M.cycles n) :
    E.θ x.val = (E.M.cycles n).subtype.rTensor A.P
      (linearPart A (stalkComplex (k := k) n (E.M.cycles n)).val (E.cycleX n) x) := by
  let C := (stalkComplex (k := k) n (E.M.cycles n)).val
  apply A.ext
  rintro (a | j)
  · rw [A.component_map, linearPart_coeff (A := A) C (E.cycleX n) x a,
      ← (E.cycle_chain n).sign]
    change _ = E.M.sign (E.X a x.val)
    rw [X_apply, E.M.sign_sq]
  · rw [A.component_map, linearPart_higher (A := A) C (E.cycleX n) x j, map_zero]
    exact E.bottom_higher n h j x.val x.property.1

/-- The resulting operators satisfy all relations of the exact heart. -/
abbrev bottomFlat (h : E.Above n) : A.Heart where
  V := E.M.cycles n
  X := E.cycleX n
  rel := by
    let C := stalkComplex (k := k) n (E.M.cycles n)
    have flat := integrable_of_injective (A := A) (C := C) (E := E)
      (i := (E.M.cycles n).subtype) (E.cycle_chain n) (E.M.cycles n).subtype_injective
      (θ := linearPart A C.val (E.cycleX n)) (E.cycle_forms n h)
    exact (linearPart_flat_iff A C.val (E.cycleX n) (fun a _ ↦ (map_zero (E.cycleX n a)).symm)
      (fun a x ↦ (map_smul (E.cycleX n a) ((-1 : k) ^ n) x).symm)).mp flat

theorem cycles_strict (h : E.Above n) :
    Strict (stalk n (E.bottomFlat n h)) E (E.M.cycles n).subtype :=
  ⟨E.cycle_chain n, E.cycle_forms n h⟩

omit [Fintype ι] in
/-- The map (x,y) ↦ x+δy from the identity disk at the bottom degree. -/
theorem pair_chain (h : E.Above n) :
    Cubic.Twist.Strict (diskComplex (k := k) n (E.M.piece n)).val E.M (E.M.pairMap n) := by
  have old := E.M.pairMap_strict n (h _ (by omega))
  exact chain (C := diskComplex n (E.M.piece n)) (D := E.C) (f := E.M.pairMap n)
    old.graded old.δ

omit [Fintype ι] in
theorem in_pair (x : E.V) (hx : x ∈ E.M.piece n) : x ∈ (E.M.pairMap n).range :=
  ⟨(⟨x, hx⟩, 0), by change x + E.M.δ 0 = x; rw [map_zero, add_zero]⟩

omit [Fintype ι] in
theorem pair_stable (h : E.Above n) :
    Stable E (diskComplex n (E.M.piece n)) (E.M.pairMap n) := by
  rintro a ⟨x, y⟩
  change A.component a (E.θ (x.val + E.M.δ y.val)) ∈ _
  rw [map_add, map_add]
  apply add_mem
  · cases a with
    | inl i => exact E.in_pair n _ (E.one_mem i n _ x.property)
    | inr j => rw [E.bottom_higher n h j _ x.property]; exact zero_mem _
  · cases a with
    | inl i =>
      have eq := congrArg (A.component (.inl i)) (E.flat y.val)
      rw [map_add, map_zero, E.one_onForms] at eq
      let z : E.M.piece n := ⟨_, E.one_mem i n _ y.property⟩
      refine ⟨(0, -z), ?_⟩
      change 0 + E.M.δ (-z.val) = _
      rw [zero_add, map_neg]
      exact (eq_neg_of_add_eq_zero_left eq).symm
    | inr j =>
      have he := E.degree (.inr j) _ _ (E.M.δ_mem n y.val y.property)
      change _ ∈ E.M.piece (n + 1 - ((A.height j + 1 : ℕ) : ℤ)) at he
      by_cases hn : A.height j = 0
      · apply E.in_pair
        simpa [hn] using he
      · rw [h _ (by omega), Submodule.mem_bot] at he
        rw [he]
        exact zero_mem _

theorem stalk_generated (M : A.Heart) : cls (stalk n M) ∈ (inclusion A).range := by
  rw [stalk_class]
  have h : inclusion A (Rep.cls M) ∈ (inclusion A).range := ⟨_, rfl⟩
  split
  · exact h
  · exact (inclusion A).range.neg_mem h

/-- Remove a nonzero subobject which is a stalk or is coefficient-acyclic. -/
theorem peel (h : Nontrivial E.V) :
    ∃ (B : Bounded A) (f : B.V →ₗ[k] E.V), Strict B E f ∧ Injective f ∧
      Nontrivial B.V ∧ cls B ∈ (inclusion A).range := by
  obtain ⟨n, hn, low⟩ := E.first_degree h
  by_cases hz : E.M.cycles n = ⊥
  · let C := diskComplex (k := k) n (E.M.piece n)
    have hi := E.M.pairMap_injective n hz
    obtain ⟨θ, hθ, flat, grade⟩ := restrict_exists (C := C) (E := E)
      (i := E.M.pairMap n) (E.pair_chain n low) hi (E.pair_stable n low)
    let B : Bounded A := ⟨C, θ, grade, flat⟩
    have : Nontrivial (E.M.piece n) := Submodule.nontrivial_iff_ne_bot.mpr hn
    refine ⟨B, E.M.pairMap n, ⟨E.pair_chain n low, hθ⟩, hi,
      inferInstanceAs (Nontrivial (E.M.piece n × E.M.piece n)), ?_⟩
    rw [B.vanish (Cubic.Twist.disk_acyclic n (0 : Module.End k (E.M.piece n)))]
    exact (inclusion A).range.zero_mem
  · exact ⟨_, _, E.cycles_strict n low, (E.M.cycles n).subtype_injective,
      Submodule.nontrivial_iff_ne_bot.mpr hz, stalk_generated n (E.bottomFlat n low)⟩

theorem generated : cls E ∈ (inclusion A).range := by
  suffices ∀ m : ℕ, ∀ F : Bounded A, finrank k F.V = m → cls F ∈ (inclusion A).range from
    this _ E rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro F hm
    by_cases hz : finrank k F.V = 0
    · have := finrank_zero_iff.mp hz
      rw [F.vanish (fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩)]
      exact (inclusion A).range.zero_mem
    obtain ⟨B, f, hf, hi, hn, mem⟩ := F.peel (finrank_pos_iff.mp (Nat.pos_of_ne_zero hz))
    have seq := quotient_exact hf hi
    have lt : finrank k (quotient hf).V < m := by
      rw [← hm, seq.dim]
      exact Nat.lt_add_of_pos_left (finrank_pos_iff.mpr hn)
    rw [seq.add]
    exact (inclusion A).range.add_mem mem (ih _ lt _ rfl)

theorem inclusion_surjective (A : Positive k ι J) : Surjective (inclusion A) := by
  have e : QuotientAddGroup.mk' (inclusion A).range = 0 := by
    apply (relations A).hom_ext
    intro B
    exact (QuotientAddGroup.eq_zero_iff _).mpr B.generated
  intro z
  exact (QuotientAddGroup.eq_zero_iff z).mp (DFunLike.congr_fun e z)

end CohesiveK.Bounded
