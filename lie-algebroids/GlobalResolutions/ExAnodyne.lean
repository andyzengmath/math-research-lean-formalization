module

public import GlobalResolutions.ExFaceMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic

/-!
# The last vertex map from `X` to `Ex X` is a strong anodyne extension

Let `X` be an arbitrary simplicial set. This file proves that the monomorphism `j_X : X → Ex X` is a
strong anodyne extension (`strongAnodyneExtensions_toEx`), and hence an anodyne extension
(`anodyneExtensions_toEx`). Strong anodyne extensions are the transfinite compositions of pushouts
of coproducts of horn inclusions. Mathlib defines them by a criterion of S. Moss (*Another approach
to the Kan–Quillen model structure*): there is a regular pairing of the nondegenerate simplices of
`Ex X` which are not in the image of `X`. A pairing is a partition of these simplices into two types
with a bijection between the types. It is regular if every simplex of type II is a face of its
partner of type I in exactly one way, and if the relation "`φ'` is a face of the partner of `φ`"
between different simplices of type II is well founded.

The simplices of `Ex X` are the maps `φ : N(P[n]) → X`, where `P[n]` is the ordered set of the
nonempty subsets of `{0, …, n}`. For a monotone map `f` we write `φ ∘ f` for `φ ∘ N(f)`. The maps
`c_k`, `ρ_k` and `e_k` between the sets `P[n]` are `Face.fill`, `Face.squash` and `Face.drop`.

* The map `φ` is *collapsed* at `k` if `φ ∘ c_k = φ` (`IsCollapsed`). The composition of all `c_k`
  is the map `A ↦ {0, …, max A}`. So `φ` is in the image of `X` if and only if it is collapsed at
  all `k`. Otherwise the *level* of `φ` is the largest `k` at which it is not collapsed (`IsLevel`).
* Let `φ` be a nondegenerate simplex of dimension `n` with the level `k`. It is of type I if `k < n`
  and `φ ∘ e_k = φ`, and of type II otherwise (`IsTypeTwo`). The partner of a simplex `φ` of type II
  is `φ ∘ ρ_k`. It has the dimension `n + 1`, and `φ` is its face `d_(k + 1) (φ ∘ ρ_k)`.
* The partner is nondegenerate, it has the same level, and it is of type I
  (`IsTypeTwo.isNondegenerate_comp_squash`, `IsLevel.comp_squash`, `comp_squash_comp_drop`).
  Conversely, a simplex `ψ` of type I with the level `k` is the partner of its face `d_(k + 1) ψ`,
  and this face is of type II (`isTypeTwo_comp_succ`).
* If `d_i (φ ∘ ρ_k) = φ`, then `i = k + 1` (`IsTypeTwo.eq_succ_of_face_eq`). If another simplex `φ'`
  of type II and of the same dimension is a face of the partner of `φ`, then the level of `φ'` is
  smaller than the level of `φ` (`IsTypeTwo.level_lt_of_face_eq`).

These statements give the pairing `pairingCore` in the sense of Mathlib.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.KanEx

universe u

variable {X : SSet.{u}} {n : ℕ}

/-! ### Collapsed indices -/

/-- A map `φ : N(P[n]) → X` is collapsed at `k` if `φ ∘ N(c_k) = φ`. -/
def IsCollapsed (φ : NerveMap (Face n) X) (k : ℕ) : Prop := φ.comp (Face.fill k) = φ

theorem isCollapsed_of_lt (φ : NerveMap (Face n) X) {k : ℕ} (h : n < k) : IsCollapsed φ k := by
  rw [IsCollapsed, Face.fill_eq_id h, NerveMap.comp_id]

/-- If `φ` is collapsed at all indices, then `φ ∘ N(A ↦ {0, …, max A}) = φ`. By `mem_range_toEx_iff`
this means that `φ` is in the image of `X`. -/
theorem comp_low_comp_max_eq {φ : NerveMap (Face n) X} (h : ∀ k, IsCollapsed φ k) :
    φ.comp (Face.low.comp Face.max) = φ := by
  have h' (m : ℕ) : φ.comp (Face.fillBelow m) = φ := by
    induction m with
    | zero => exact NerveMap.comp_id φ
    | succ m ih =>
      exact (congrArg (fun ψ => NerveMap.comp ψ (Face.fillBelow m)) (h m)).trans ih
  rw [← Face.fillBelow_eq]
  exact h' (n + 1)

/-- If `φ ∘ N(A ↦ {0, …, max A}) = φ`, that is, if `φ` is in the image of `X`, then `φ` is collapsed
at all indices. -/
theorem isCollapsed_of_comp_low_comp_max_eq {φ : NerveMap (Face n) X}
    (h : φ.comp (Face.low.comp Face.max) = φ) (k : ℕ) : IsCollapsed φ k := by
  have e := congrArg φ.comp (Face.low_comp_max_comp_fill (n := n) k)
  exact (congrArg (fun ψ => NerveMap.comp ψ (Face.fill k)) h).symm.trans (e.trans h)

/-- The number `k` is the level of `φ` if it is the largest index at which `φ` is not collapsed. -/
structure IsLevel (φ : NerveMap (Face n) X) (k : ℕ) : Prop where
  /-- The map is not collapsed at `k`. -/
  not_isCollapsed : ¬ IsCollapsed φ k
  /-- The map is collapsed at all larger indices. -/
  isCollapsed : ∀ j, k < j → IsCollapsed φ j

theorem IsLevel.unique {φ : NerveMap (Face n) X} {k k' : ℕ} (h : IsLevel φ k)
    (h' : IsLevel φ k') : k = k' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h'.not_isCollapsed (h.isCollapsed _ hlt)
  · exact h.not_isCollapsed (h'.isCollapsed _ hlt)

/-- If `φ ∘ N(A ↦ {0, …, max A}) ≠ φ`, that is, if `φ` is not in the image of `X`, then `φ` has a
level. -/
theorem exists_isLevel {φ : NerveMap (Face n) X} (h : φ.comp (Face.low.comp Face.max) ≠ φ) :
    ∃ k : Fin (n + 1), IsLevel φ k := by
  classical
  obtain ⟨k₀, hk₀⟩ : ∃ k, ¬ IsCollapsed φ k := by
    by_contra! H
    exact h (comp_low_comp_max_eq H)
  have hb {k : ℕ} (hk : ¬ IsCollapsed φ k) : k ≤ n :=
    not_lt.mp fun h => hk (isCollapsed_of_lt φ h)
  have hs := Nat.findGreatest_spec (P := fun k => ¬ IsCollapsed φ k) (hb hk₀) hk₀
  refine ⟨⟨_, Nat.lt_succ_of_le (Nat.findGreatest_le n)⟩, hs, fun j hj => ?_⟩
  by_contra hj'
  exact Nat.findGreatest_is_greatest hj (hb hj') hj'

/-! ### Nondegenerate simplices -/

/-- A map `φ : N(P[n]) → X` is nondegenerate if it is a nondegenerate simplex of `Ex X`. -/
def IsNondegenerate (φ : NerveMap (Face n) X) : Prop :=
  (exEquiv X n).symm φ ∈ (SSet.ex.obj X).nonDegenerate n

theorem not_isNondegenerate_comp (χ : NerveMap (Face n) X) (j : Fin (n + 1)) :
    ¬ IsNondegenerate (χ.comp (Face.map j.predAbove)) := by
  have h : (exEquiv X (n + 1)).symm (χ.comp (Face.map j.predAbove)) =
      (SSet.ex.obj X).σ j ((exEquiv X n).symm χ) := by
    rw [Equiv.symm_apply_eq, exEquiv_σ, Equiv.apply_symm_apply]
  rw [IsNondegenerate, h, SSet.mem_nonDegenerate_iff_notMem_degenerate, not_not]
  exact SSet.σ_mem_degenerate _ _ _

theorem exists_eq_comp_of_not_isNondegenerate {φ : NerveMap (Face (n + 1)) X}
    (h : ¬ IsNondegenerate φ) : ∃ (j : Fin (n + 1)) (χ : NerveMap (Face n) X),
      φ = χ.comp (Face.map j.predAbove) := by
  rw [IsNondegenerate, SSet.mem_nonDegenerate_iff_notMem_degenerate, not_not,
    SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at h
  obtain ⟨j, χ, hχ⟩ := h
  refine ⟨j, exEquiv X n χ, ?_⟩
  rw [← exEquiv_σ, hχ, Equiv.apply_symm_apply]

theorem isNondegenerate_of_eq_zero (φ : NerveMap (Face n) X) (h : n = 0) : IsNondegenerate φ := by
  subst h
  rw [IsNondegenerate, SSet.nonDegenerate_zero]
  exact Set.mem_univ _

/-! ### Simplices of type II and their partners -/

/-- A map `φ : N(P[n]) → X` is of type II with the level `k` if it is nondegenerate, if `k` is its
level, and if not both `k < n` and `φ ∘ N(e_k) = φ`. -/
structure IsTypeTwo (φ : NerveMap (Face n) X) (k : Fin (n + 1)) : Prop where
  /-- The map is a nondegenerate simplex. -/
  isNondegenerate : IsNondegenerate φ
  /-- The index `k` is the largest one at which the map is not collapsed. -/
  isLevel : IsLevel φ k
  /-- The map is not of type I. -/
  comp_drop_ne : (k : ℕ) < n → φ.comp (Face.drop k) ≠ φ

/-- The map `φ` is the face `d_(k + 1)` of the map `φ ∘ N(ρ_k)`. -/
theorem comp_squash_comp_succ (φ : NerveMap (Face n) X) (k : Fin (n + 1)) :
    (φ.comp (Face.squash k)).comp (Face.map k.succ.succAbove) = φ :=
  congrArg φ.comp (Face.squash_comp_succ k)

/-- The map `ψ = φ ∘ N(ρ_k)` satisfies `ψ ∘ N(e_k) = ψ`. -/
theorem comp_squash_comp_drop (φ : NerveMap (Face n) X) (k : Fin (n + 1)) :
    (φ.comp (Face.squash k)).comp (Face.drop k) = φ.comp (Face.squash k) :=
  congrArg φ.comp (Face.squash_comp_drop k)

/-- If `k` is the level of `φ`, then it is also the level of `φ ∘ N(ρ_k)`. -/
theorem IsLevel.comp_squash {φ : NerveMap (Face n) X} {k : Fin (n + 1)} (h : IsLevel φ k) :
    IsLevel (φ.comp (Face.squash k)) k where
  not_isCollapsed H := h.not_isCollapsed (by
    have e : (φ.comp (Face.fill k)).comp (Face.squash k) = φ.comp (Face.squash k) :=
      (congrArg φ.comp (Face.squash_comp_fill_self k)).symm.trans H
    have e' := congrArg (fun ψ => NerveMap.comp ψ (Face.map k.succ.succAbove)) e
    exact (comp_squash_comp_succ (φ.comp (Face.fill k)) k).symm.trans
      (e'.trans (comp_squash_comp_succ φ k)))
  isCollapsed j hj := by
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h' | h'
    · refine (congrArg φ.comp (Face.squash_comp_fill_of_lt k h')).trans ?_
      exact congrArg (fun ψ => NerveMap.comp ψ (Face.squash k)) (h.isCollapsed j h')
    · rw [← h']
      exact congrArg φ.comp (Face.squash_comp_fill_succ k)

namespace IsTypeTwo

variable {φ φ' : NerveMap (Face n) X} {k k' : Fin (n + 1)}

/-- The partner of a simplex of type II is nondegenerate. -/
theorem isNondegenerate_comp_squash (h : IsTypeTwo φ k) :
    IsNondegenerate (φ.comp (Face.squash k)) := by
  by_contra hd
  obtain ⟨j, χ, hχ⟩ := exists_eq_comp_of_not_isNondegenerate hd
  have h₁ : φ = χ.comp ((Face.map j.predAbove).comp (Face.map k.succ.succAbove)) :=
    (comp_squash_comp_succ φ k).symm.trans
      (congrArg (fun ψ => NerveMap.comp ψ (Face.map k.succ.succAbove)) hχ)
  by_cases hjk : (j : ℕ) = k
  · rw [Face.degeneracy_comp_face_self j k.succ (Or.inr (by simp [hjk])), NerveMap.comp_id] at h₁
    refine h.isLevel.not_isCollapsed ?_
    have h₂ := congrArg (fun ψ => NerveMap.comp ψ (Face.map k.castSucc.succAbove)) hχ
    have e₁ : (φ.comp (Face.squash k)).comp (Face.map k.castSucc.succAbove) =
        φ.comp (Face.fill k) := congrArg φ.comp (Face.squash_comp_castSucc k)
    have e₂ : (χ.comp (Face.map j.predAbove)).comp (Face.map k.castSucc.succAbove) = χ :=
      congrArg χ.comp (Face.degeneracy_comp_face_self j k.castSucc (Or.inl (by simp [hjk])))
    exact e₁.symm.trans (h₂.trans (e₂.trans h₁.symm))
  by_cases hjk' : (j : ℕ) = k + 1
  · rw [Face.degeneracy_comp_face_self j k.succ (Or.inl (by simp [hjk'])), NerveMap.comp_id] at h₁
    have hk : (k : ℕ) < n := by have := j.2; omega
    refine h.comp_drop_ne hk ?_
    let i : Fin (n + 2) := ⟨k + 2, by omega⟩
    have h₂ := congrArg (fun ψ => NerveMap.comp ψ (Face.map i.succAbove)) hχ
    have e₁ : (φ.comp (Face.squash k)).comp (Face.map i.succAbove) = φ.comp (Face.drop k) :=
      congrArg φ.comp (Face.squash_comp_face k i rfl)
    have e₂ : (χ.comp (Face.map j.predAbove)).comp (Face.map i.succAbove) = χ :=
      congrArg χ.comp (Face.degeneracy_comp_face_self j i (Or.inr (by simp [i, hjk'])))
    exact e₁.symm.trans (h₂.trans (e₂.trans h₁.symm))
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := j.2; have := k.2; omega⟩
    have hn := h.isNondegenerate
    have hj := j.2
    have hk := k.2
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · rw [Face.degeneracy_comp_face_of_gt j k.succ k ⟨j, by omega⟩ (by simpa using hlt)
        (by simp) rfl] at h₁
      rw [h₁] at hn
      exact not_isNondegenerate_comp (χ.comp (Face.map (Fin.succAbove k))) _ hn
    · rw [Face.degeneracy_comp_face_of_lt j k.succ ⟨k + 1, by omega⟩ ⟨j - 1, by omega⟩
        (by simp; omega) (by simp) (by simp; omega)] at h₁
      rw [h₁] at hn
      exact not_isNondegenerate_comp (χ.comp (Face.map (Fin.succAbove _))) _ hn

/-- The simplex `φ` is a face of its partner in exactly one way. -/
theorem eq_succ_of_face_eq (h : IsTypeTwo φ k) {i : Fin (n + 2)}
    (hi : (φ.comp (Face.squash k)).comp (Face.map i.succAbove) = φ) : i = k.succ := by
  rcases lt_trichotomy (i : ℕ) (k + 1) with h' | h' | h'
  · refine absurd ?_ h.isLevel.not_isCollapsed
    rcases Nat.lt_succ_iff_lt_or_eq.mp h' with hlt | heq
    · have e := congrArg φ.comp (Face.squash_comp_face_comp_fill_self k i hlt)
      exact (congrArg (fun ψ => NerveMap.comp ψ (Face.fill k)) hi).symm.trans (e.trans hi)
    · obtain rfl : i = k.castSucc := Fin.ext heq
      exact (congrArg φ.comp (Face.squash_comp_castSucc k)).symm.trans hi
  · exact Fin.ext (by simpa using h')
  · have hk : (k : ℕ) < n := by have := i.2; omega
    refine absurd ?_ (h.comp_drop_ne hk)
    have e := congrArg φ.comp (Face.squash_comp_face_comp_drop k i h')
    exact (congrArg (fun ψ => NerveMap.comp ψ (Face.drop k)) hi).symm.trans (e.trans hi)

/-- If another simplex `φ'` of type II and of the same dimension is a face of the partner of `φ`,
then the level of `φ'` is smaller than the level of `φ`. -/
theorem level_lt_of_face_eq (h : IsTypeTwo φ k) (h' : IsTypeTwo φ' k') {i : Fin (n + 2)}
    (hi : i ≠ k.succ) (e : (φ.comp (Face.squash k)).comp (Face.map i.succAbove) = φ') :
    (k' : ℕ) < k := by
  subst e
  have hk' := h'.isLevel.not_isCollapsed
  rcases lt_trichotomy (i : ℕ) (k + 1) with hik | hik | hik
  · by_contra hkk'
    refine hk' ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | heq
    · rcases Nat.lt_or_eq_of_le (not_lt.mp hkk') with hj | hj
      · refine (congrArg φ.comp (Face.squash_comp_face_comp_fill_of_lt k i hlt hj)).trans ?_
        exact congrArg (fun ψ => NerveMap.comp ψ ((Face.squash k).comp (Face.map i.succAbove)))
          (h.isLevel.isCollapsed _ hj)
      · rw [← hj]
        exact congrArg φ.comp (Face.squash_comp_face_comp_fill_self k i hlt)
    · obtain rfl : i = k.castSucc := Fin.ext heq
      have e : (φ.comp (Face.squash k)).comp (Face.map k.castSucc.succAbove) =
          φ.comp (Face.fill k) := congrArg φ.comp (Face.squash_comp_castSucc k)
      rw [e]
      rcases Nat.lt_or_eq_of_le (not_lt.mp hkk') with hj | hj
      · refine (congrArg φ.comp (Face.fill_comm (n := n) k k')).trans ?_
        exact congrArg (fun ψ => NerveMap.comp ψ (Face.fill k)) (h.isLevel.isCollapsed _ hj)
      · rw [← hj]
        exact congrArg φ.comp (Face.fill_comp_fill (n := n) k)
  · exact absurd (Fin.ext (by simpa using hik)) hi
  · have hkn : (k : ℕ) < n := by have := i.2; omega
    have hc {j : ℕ} (hj : (k : ℕ) < j) :
        IsCollapsed ((φ.comp (Face.squash k)).comp (Face.map i.succAbove)) j := by
      have hj' := h.isLevel.isCollapsed j hj
      rcases lt_or_ge j i with hji | hji
      · obtain ⟨j, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hkj | hkj
        · refine (congrArg φ.comp (Face.squash_comp_face_comp_fill_of_gt k i hkj hji)).trans ?_
          exact congrArg (fun ψ => NerveMap.comp ψ ((Face.squash k).comp (Face.map i.succAbove)))
            (h.isLevel.isCollapsed _ hkj)
        · rw [← hkj]
          exact congrArg φ.comp (Face.squash_comp_face_comp_fill_succ k i hik)
      · have e₁ := congrArg φ.comp (Face.fill_comp_squash_comp_face_comp_fill k i hik hji)
        have e₂ := congrArg
          (fun ψ => NerveMap.comp ψ ((Face.squash k).comp (Face.map i.succAbove))) hj'
        have e₃ := congrArg (fun ψ => NerveMap.comp ψ (Face.fill j)) e₂
        exact e₃.symm.trans (e₁.trans e₂)
    have hle : (k' : ℕ) ≤ k := not_lt.mp fun hlt => hk' (hc hlt)
    refine lt_of_le_of_ne hle fun heq => h'.comp_drop_ne (by omega) ?_
    rw [heq]
    exact congrArg φ.comp (Face.squash_comp_face_comp_drop k i hik)

end IsTypeTwo

/-! ### Simplices of type I -/

section TypeOne

variable {ψ : NerveMap (Face (n + 1)) X} {k : Fin (n + 1)}

/-- A simplex `ψ` with `ψ ∘ N(e_k) = ψ` is the composition of its face `d_(k + 1) ψ` with
`N(ρ_k)`. -/
theorem comp_succ_comp_squash (he : ψ.comp (Face.drop k) = ψ) :
    (ψ.comp (Face.map k.succ.succAbove)).comp (Face.squash k) = ψ :=
  (congrArg ψ.comp (Face.succ_comp_squash k)).trans he

theorem isLevel_comp_succ (hk : IsLevel ψ k) (he : ψ.comp (Face.drop k) = ψ) :
    IsLevel (ψ.comp (Face.map k.succ.succAbove)) k := by
  have hφ := comp_succ_comp_squash he
  set φ := ψ.comp (Face.map k.succ.succAbove)
  constructor
  · intro H
    refine hk.not_isCollapsed ?_
    rw [IsCollapsed, ← hφ]
    exact (congrArg φ.comp (Face.squash_comp_fill_self k)).trans
      (congrArg (fun χ => NerveMap.comp χ (Face.squash k)) H)
  · intro j hj
    have h := hk.isCollapsed (j + 1) (by omega)
    rw [IsCollapsed, ← hφ] at h
    have h' : (φ.comp (Face.fill j)).comp (Face.squash k) = φ.comp (Face.squash k) :=
      (congrArg φ.comp (Face.squash_comp_fill_of_lt k hj)).symm.trans h
    exact (comp_squash_comp_succ (φ.comp (Face.fill j)) k).symm.trans
      ((congrArg (fun χ => NerveMap.comp χ (Face.map k.succ.succAbove)) h').trans
        (comp_squash_comp_succ φ k))

/-- Every simplex of type I is the partner of a simplex of type II. Let `ψ` be a nondegenerate
simplex of dimension `n + 1` and of level `k ≤ n` with `ψ ∘ N(e_k) = ψ`. Then the face `d_(k + 1) ψ`
is of type II with the level `k`. -/
theorem isTypeTwo_comp_succ (hd : IsNondegenerate ψ) (hk : IsLevel ψ k)
    (he : ψ.comp (Face.drop k) = ψ) : IsTypeTwo (ψ.comp (Face.map k.succ.succAbove)) k := by
  have hφ := comp_succ_comp_squash he
  have hl := isLevel_comp_succ hk he
  set φ := ψ.comp (Face.map k.succ.succAbove)
  refine ⟨?_, hl, fun hkn H => ?_⟩
  · by_contra hn
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exact hn (isNondegenerate_of_eq_zero φ h0)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨j, χ, hχ⟩ := exists_eq_comp_of_not_isNondegenerate hn
    have hj := j.2
    have hk' := k.2
    have e : ψ = χ.comp ((Face.map j.predAbove).comp (Face.squash k)) :=
      hφ.symm.trans (congrArg (fun χ => NerveMap.comp χ (Face.squash k)) hχ)
    rcases lt_trichotomy (j : ℕ) k with hjk | hjk | hjk
    · rw [Face.degeneracy_comp_squash_of_lt j k ⟨k - 1, by omega⟩ hjk (by simp; omega)] at e
      rw [e] at hd
      exact not_isNondegenerate_comp (χ.comp (Face.squash _)) _ hd
    · have h₁ : χ.comp (Face.squash j) = χ.comp (Face.map j.predAbove) := by
        have h := hl.isCollapsed (k + 1) (by omega)
        rw [IsCollapsed, hχ, ← hjk] at h
        exact h
      have h₂ : χ.comp (Face.fill j) = χ := by
        have h := congrArg (fun χ => NerveMap.comp χ (Face.map j.castSucc.succAbove)) h₁
        have e₁ : (χ.comp (Face.squash j)).comp (Face.map j.castSucc.succAbove) =
            χ.comp (Face.fill j) := congrArg χ.comp (Face.squash_comp_castSucc j)
        have e₂ : (χ.comp (Face.map j.predAbove)).comp (Face.map j.castSucc.succAbove) = χ :=
          congrArg χ.comp (Face.degeneracy_comp_face_self j j.castSucc (Or.inl rfl))
        exact e₁.symm.trans (h.trans e₂)
      have h₃ := congrArg (fun χ => NerveMap.comp χ (Face.map j.predAbove)) h₂
      refine hl.not_isCollapsed ?_
      rw [IsCollapsed, hχ, ← hjk]
      exact (congrArg (fun χ => NerveMap.comp χ (Face.fill j)) h₃).symm.trans
        ((congrArg χ.comp (Face.fill_comp_degeneracy_comp_fill j)).trans h₃)
    · rw [Face.degeneracy_comp_squash_of_gt j k ⟨k, by omega⟩ hjk rfl] at e
      rw [e] at hd
      exact not_isNondegenerate_comp (χ.comp (Face.squash _)) _ hd
  · let j : Fin (n + 1) := ⟨k + 1, by omega⟩
    have e : ψ = φ.comp (Face.map j.predAbove) := by
      refine hφ.symm.trans ((congrArg (fun χ => NerveMap.comp χ (Face.squash k)) H).symm.trans ?_)
      refine (congrArg φ.comp (Face.drop_comp_squash k j rfl)).trans ?_
      exact congrArg (fun χ => NerveMap.comp χ (Face.map j.predAbove)) H
    rw [e] at hd
    exact not_isNondegenerate_comp φ j hd

end TypeOne

/-! ### The pairing -/

/-- The simplices of type II of `Ex X`: a dimension, a map `φ : N(P[n]) → X` and its level `k`, such
that `φ` is of type II. -/
structure TypeTwo (X : SSet.{u}) where
  /-- The dimension of the simplex. -/
  dim : ℕ
  /-- The simplex as a map `N(P[n]) → X`. -/
  map : NerveMap (Face dim) X
  /-- The level of the simplex. -/
  level : Fin (dim + 1)
  /-- The simplex is of type II. -/
  isTypeTwo : IsTypeTwo map level

namespace TypeTwo

/-- The partner `φ ∘ N(ρ_k)` of a simplex `φ` of type II with the level `k`, as a simplex of
`Ex X`. -/
def partner (s : TypeTwo X) : (SSet.ex.obj X) _⦋s.dim + 1⦌ :=
  (exEquiv X (s.dim + 1)).symm (s.map.comp (Face.squash s.level))

theorem δ_partner (s : TypeTwo X) (i : Fin (s.dim + 2)) :
    (SSet.ex.obj X).δ i s.partner = (exEquiv X s.dim).symm
      ((s.map.comp (Face.squash s.level)).comp (Face.map i.succAbove)) := by
  rw [Equiv.eq_symm_apply, exEquiv_δ, partner, Equiv.apply_symm_apply]

/-- A simplex of type II is the face `d_(k + 1)` of its partner. -/
theorem δ_succ_partner (s : TypeTwo X) :
    (SSet.ex.obj X).δ s.level.succ s.partner = (exEquiv X s.dim).symm s.map := by
  rw [δ_partner, comp_squash_comp_succ]

end TypeTwo

theorem notMem_range_toEx_of_isLevel {φ : NerveMap (Face n) X} {k : ℕ} (h : IsLevel φ k) :
    (exEquiv X n).symm φ ∉ (SSet.Subcomplex.range (toEx.app X)).obj (op ⦋n⦌) := by
  rw [mem_range_toEx_iff, Equiv.apply_symm_apply]
  exact fun H => h.not_isCollapsed (isCollapsed_of_comp_low_comp_max_eq H k)

/-- The pairing of the nondegenerate simplices of `Ex X` which are not in the image of `X`. It is
indexed by the simplices `φ` of type II. The corresponding simplex of type I is `φ ∘ N(ρ_k)`, where
`k` is the level of `φ`, and `φ` is its face `d_(k + 1) (φ ∘ N(ρ_k))`. -/
def pairingCore (X : SSet.{u}) : (SSet.Subcomplex.range (toEx.app X)).PairingCore where
  ι := TypeTwo X
  dim s := s.dim
  simplex s := s.partner
  index s := s.level.succ
  nonDegenerate₁ s := s.isTypeTwo.isNondegenerate_comp_squash
  nonDegenerate₂ s := by
    rw [s.δ_succ_partner]
    exact s.isTypeTwo.isNondegenerate
  notMem₁ s := notMem_range_toEx_of_isLevel s.isTypeTwo.isLevel.comp_squash
  notMem₂ s := by
    rw [s.δ_succ_partner]
    exact notMem_range_toEx_of_isLevel s.isTypeTwo.isLevel
  injective_type₁' {s t} h := by
    obtain ⟨n, φ, k, hs⟩ := s
    obtain ⟨n', φ', k', ht⟩ := t
    obtain rfl : n = n' := Nat.succ_injective (SSet.S.dim_eq_of_mk_eq h)
    have e : φ.comp (Face.squash k) = φ'.comp (Face.squash k') :=
      (exEquiv X (n + 1)).symm.injective ((SSet.S.ext_iff _ _).mp h)
    obtain rfl : k = k' :=
      Fin.ext (hs.isLevel.comp_squash.unique (e ▸ ht.isLevel.comp_squash))
    obtain rfl : φ = φ' := (comp_squash_comp_succ φ k).symm.trans
      ((congrArg (fun ψ => NerveMap.comp ψ (Face.map k.succ.succAbove)) e).trans
        (comp_squash_comp_succ φ' k))
    rfl
  injective_type₂' {s t} h := by
    rw [s.δ_succ_partner, t.δ_succ_partner] at h
    obtain ⟨n, φ, k, hs⟩ := s
    obtain ⟨n', φ', k', ht⟩ := t
    obtain rfl : n = n' := SSet.S.dim_eq_of_mk_eq h
    obtain rfl : φ = φ' := (exEquiv X n).symm.injective ((SSet.S.ext_iff _ _).mp h)
    obtain rfl : k = k' := Fin.ext (hs.isLevel.unique ht.isLevel)
    rfl
  type₁_ne_type₂' s t h := by
    rw [t.δ_succ_partner] at h
    obtain ⟨n, φ, k, hs⟩ := s
    obtain ⟨n', φ', k', ht⟩ := t
    obtain rfl : n + 1 = n' := SSet.S.dim_eq_of_mk_eq h
    have e : φ.comp (Face.squash k) = φ' :=
      (exEquiv X (n + 1)).symm.injective ((SSet.S.ext_iff _ _).mp h)
    have hk : (k : ℕ) = k' := hs.isLevel.comp_squash.unique (e ▸ ht.isLevel)
    refine ht.comp_drop_ne (by omega) ?_
    rw [← hk, ← e]
    exact comp_squash_comp_drop φ k
  surjective' x := by
    obtain ⟨n, x, hx, hx', rfl⟩ := x.mk_surjective
    obtain ⟨φ, rfl⟩ := (exEquiv X n).symm.surjective x
    rw [mem_range_toEx_iff, Equiv.apply_symm_apply] at hx'
    obtain ⟨k, hk⟩ := exists_isLevel hx'
    by_cases h : (k : ℕ) < n ∧ φ.comp (Face.drop k) = φ
    · obtain ⟨hkn, he⟩ := h
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      let k' : Fin (m + 1) := ⟨k, hkn⟩
      refine ⟨⟨m, φ.comp (Face.map k'.succ.succAbove), k', isTypeTwo_comp_succ hx hk he⟩,
        Or.inl ?_⟩
      exact congrArg (fun ψ => SSet.S.mk ((exEquiv X (m + 1)).symm ψ))
        (comp_succ_comp_squash (k := k') he).symm
    · let s : TypeTwo X := ⟨n, φ, k, ⟨hx, hk, fun hkn he => h ⟨hkn, he⟩⟩⟩
      exact ⟨s, Or.inr (congrArg SSet.S.mk s.δ_succ_partner.symm)⟩

/-- Every simplex of type II is a face of its partner in exactly one way. -/
instance isProper_pairingCore (X : SSet.{u}) : (pairingCore X).IsProper where
  isUniquelyCodimOneFace (s : TypeTwo X) := by
    refine (SSet.S.IsUniquelyCodimOneFace.iff _ _).mpr
      ⟨s.level.succ, rfl, fun (i : Fin (s.dim + 2)) hi => ?_⟩
    have h : (SSet.ex.obj X).δ i s.partner = (SSet.ex.obj X).δ s.level.succ s.partner := hi
    rw [s.δ_succ_partner, s.δ_partner] at h
    exact s.isTypeTwo.eq_succ_of_face_eq ((exEquiv X s.dim).symm.injective h)

/-- The level is a weak rank function in the sense of Mathlib: if a simplex of type II is a face of
the partner of another simplex of type II of the same dimension, then its level is smaller. -/
def levelRankFunction (X : SSet.{u}) : (pairingCore X).WeakRankFunction ℕ where
  rank s := (s.level : ℕ)
  lt {s t} hst hd := by
    obtain ⟨hne, hlt⟩ := hst
    obtain ⟨f, hf, e⟩ := SSet.N.le_iff_exists_mono.mp (SSet.Subcomplex.N.le_iff.mp hlt.le)
    obtain ⟨n, φ, k, hs⟩ := s
    obtain ⟨n', φ', k', ht⟩ := t
    obtain rfl : n = n' := hd
    obtain ⟨i, rfl⟩ := @SimplexCategory.eq_δ_of_mono n f hf
    let s : TypeTwo X := ⟨n, φ, k, hs⟩
    let t : TypeTwo X := ⟨n, φ', k', ht⟩
    have e' : (SSet.ex.obj X).δ i t.partner = (SSet.ex.obj X).δ s.level.succ s.partner := e
    rw [s.δ_succ_partner, t.δ_partner] at e'
    have e'' : (φ'.comp (Face.squash k')).comp (Face.map i.succAbove) = φ :=
      (exEquiv X n).symm.injective e'
    refine ht.level_lt_of_face_eq hs (fun hi => hne ?_) e''
    rw [hi, comp_squash_comp_succ] at e''
    subst e''
    obtain rfl : k = k' := Fin.ext (hs.isLevel.unique ht.isLevel)
    rfl

/-- The pairing `pairingCore X` is regular, since the level is a weak rank function. -/
instance isRegular_pairingCore (X : SSet.{u}) : (pairingCore X).IsRegular :=
  (levelRankFunction X).isRegular

/-- For every simplicial set `X` the last vertex map `X → Ex X` is a strong anodyne extension: it is
a transfinite composition of pushouts of coproducts of horn inclusions. -/
theorem strongAnodyneExtensions_toEx (X : SSet.{u}) :
    SSet.strongAnodyneExtensions (toEx.app X) :=
  ⟨mono_toEx X, (pairingCore X).pairing, inferInstance⟩

/-- For every simplicial set `X` the last vertex map `X → Ex X` is an anodyne extension. -/
theorem anodyneExtensions_toEx (X : SSet.{u}) : SSet.anodyneExtensions (toEx.app X) :=
  SSet.strongAnodyneExtensions_le_anodyneExtensions _ (strongAnodyneExtensions_toEx X)

end GlobalResolutions.KanEx
