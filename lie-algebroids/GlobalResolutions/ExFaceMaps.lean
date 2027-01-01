module

public import GlobalResolutions.ExFunctor

/-!
# Three families of monotone maps between sets of faces

Let `P[n]` be the set of the nonempty subsets of `{0, …, n}`, ordered by inclusion. Let `δ_i` and
`σ_i` be the maps between the sets `P[n]` which are induced by the cofaces and the codegeneracies.
This file studies three families of monotone maps, which are used in the proof that the last vertex
map `X → Ex X` is a strong anodyne extension:

* `Face.fill k`, written `c_k : P[n] → P[n]`, sends `A` to `A ∪ {0, …, k}` if `k ∈ A`, and to `A`
  otherwise;
* `Face.squash k`, written `ρ_k : P[n + 1] → P[n]` and defined for `k ≤ n`, sends `A` to
  `σ_k(A) ∪ {0, …, k}` if `k + 1 ∈ A`, and to `σ_k(A)` otherwise; so `ρ_k = σ_k ∘ c_(k + 1)`;
* `Face.drop k`, written `e_k : P[n] → P[n]`, sends `A` to `(A ∖ {k + 1}) ∪ {0, …, k}` if
  `k + 1 ∈ A`, and to `A` otherwise; so `e_k = δ_(k + 1) ∘ ρ_k` on `P[n + 1]` for `k ≤ n`
  (`Face.succ_comp_squash`).

The composition of all `c_k` is the map `A ↦ {0, …, max A}` (`Face.fillBelow_eq`).

All identities between compositions of these maps are equalities of finite sets for each `A`. The
sets are described by the natural numbers which they contain (`Face.Has`). So every identity is a
statement of propositional logic and linear arithmetic.
-/

@[expose] public section

noncomputable section

namespace GlobalResolutions.KanEx.Face

variable {m n : ℕ}

/-! ### Membership of natural numbers -/

/-- The natural number `i` is an element of the nonempty subset `A` of `{0, …, n}`. -/
def Has (A : Face n) (i : ℕ) : Prop := ∃ h : i < n + 1, (⟨i, h⟩ : Fin (n + 1)) ∈ A.1

theorem Has.lt {A : Face n} {i : ℕ} (h : A.Has i) : i < n + 1 := h.1

theorem has_val {A : Face n} (i : Fin (n + 1)) : A.Has i ↔ i ∈ A.1 :=
  ⟨fun h => h.2, fun h => ⟨i.2, h⟩⟩

theorem exists_has (A : Face n) : ∃ i, A.Has i := by
  obtain ⟨i, hi⟩ := A.2
  exact ⟨i, (has_val i).mpr hi⟩

theorem Has.mono {A B : Face n} (h : A ≤ B) {i : ℕ} (hi : A.Has i) : B.Has i :=
  ⟨hi.1, h hi.2⟩

theorem ext_has {A B : Face n} (h : ∀ i, A.Has i ↔ B.Has i) : A = B :=
  Subtype.ext (Finset.ext fun i => (has_val i).symm.trans ((h i).trans (has_val i)))

theorem hom_ext_has {f g : Face m →o Face n} (h : ∀ A i, (f A).Has i ↔ (g A).Has i) : f = g :=
  OrderHom.ext _ _ (funext fun A => ext_has (h A))

theorem val_succAbove (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (i.succAbove j : ℕ) = if (j : ℕ) < i then (j : ℕ) else j + 1 := by
  rw [Fin.succAbove]
  split_ifs with h h' h'
  · rfl
  · exact absurd h h'
  · exact absurd h' h
  · rfl

theorem val_predAbove (i : Fin (n + 1)) (j : Fin (n + 2)) :
    (i.predAbove j : ℕ) = if (j : ℕ) ≤ i then (j : ℕ) else j - 1 := by
  rw [Fin.predAbove]
  split_ifs with h h' h'
  · exact absurd h (not_lt_of_ge h')
  · rfl
  · rfl
  · exact absurd (lt_of_not_ge h') h

theorem has_map_iff (θ : Fin (m + 1) → Fin (n + 1)) (A : Face m) (t : ℕ) :
    (map θ A).Has t ↔ ∃ j : Fin (m + 1), A.Has j ∧ (θ j : ℕ) = t := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨j, hj, e⟩ := Finset.mem_image.mp h
    exact ⟨j, (has_val j).mpr hj, congrArg Fin.val e⟩
  · rintro ⟨j, hj, rfl⟩
    exact (has_val _).mpr (Finset.mem_image_of_mem θ ((has_val j).mp hj))

/-- The elements of `δ_i(A)`. -/
theorem has_map_succAbove (i : Fin (n + 2)) (A : Face n) (t : ℕ) :
    (map i.succAbove A).Has t ↔ (t < i ∧ A.Has t) ∨ (i < t ∧ A.Has (t - 1)) := by
  rw [has_map_iff]
  constructor
  · rintro ⟨j, hj, e⟩
    rw [val_succAbove] at e
    grind
  · rintro (⟨ht, h⟩ | ⟨ht, h⟩)
    · exact ⟨⟨t, h.lt⟩, h, by rw [val_succAbove]; grind⟩
    · exact ⟨⟨t - 1, h.lt⟩, h, by rw [val_succAbove]; grind⟩

/-- The elements of `σ_i(A)`. -/
theorem has_map_predAbove (i : Fin (n + 1)) (A : Face (n + 1)) (t : ℕ) :
    (map i.predAbove A).Has t ↔ (t ≤ i ∧ A.Has t) ∨ (i ≤ t ∧ A.Has (t + 1)) := by
  rw [has_map_iff]
  constructor
  · rintro ⟨j, hj, e⟩
    rw [val_predAbove] at e
    grind
  · rintro (⟨ht, h⟩ | ⟨ht, h⟩)
    · exact ⟨⟨t, h.lt⟩, h, by rw [val_predAbove]; grind⟩
    · exact ⟨⟨t + 1, h.lt⟩, h, by rw [val_predAbove]; grind⟩

/-! ### The three families of maps -/

open Classical in
/-- The monotone map `P[m] → P[n]` which sends `A` to the set of the elements `i` of `{0, …, n}`
with the property `p A i`. -/
def ofProp (p : Face m → ℕ → Prop) (h : ∀ A, ∃ i, i < n + 1 ∧ p A i)
    (h' : ∀ A B, A ≤ B → ∀ i, p A i → p B i) : Face m →o Face n where
  toFun A := ⟨Finset.univ.filter fun i : Fin (n + 1) => p A i, by
    obtain ⟨i, hi, hp⟩ := h A
    exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩⟩
  monotone' A B hAB := Finset.monotone_filter_right _ fun i _ => h' A B hAB i

open Classical in
theorem has_ofProp (p : Face m → ℕ → Prop) (h : ∀ A, ∃ i, i < n + 1 ∧ p A i)
    (h' : ∀ A B, A ≤ B → ∀ i, p A i → p B i) (A : Face m) (i : ℕ) :
    (ofProp p h h' A).Has i ↔ i < n + 1 ∧ p A i := by
  constructor
  · rintro ⟨hi, hm⟩
    exact ⟨hi, (Finset.mem_filter.mp hm).2⟩
  · rintro ⟨hi, hp⟩
    exact ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩

/-- The monotone map `c_k : P[n] → P[n]` which sends `A` to `A ∪ {0, …, k}` if `k` is an element of
`A`, and to `A` otherwise. -/
def fill (k : ℕ) : Face n →o Face n :=
  ofProp (fun A i => A.Has i ∨ (i ≤ k ∧ A.Has k))
    (fun A => by
      obtain ⟨i, hi⟩ := A.exists_has
      exact ⟨i, hi.lt, Or.inl hi⟩)
    (fun A B h i hi => hi.imp (Has.mono h) (And.imp_right (Has.mono h)))

theorem has_fill (k : ℕ) (A : Face n) (i : ℕ) :
    (fill k A).Has i ↔ A.Has i ∨ (i ≤ k ∧ A.Has k) := by
  rw [fill, has_ofProp]
  have h (i : ℕ) : A.Has i → i < n + 1 := Has.lt
  grind

/-- The monotone map `e_k : P[n] → P[n]` which sends `A` to `(A ∖ {k + 1}) ∪ {0, …, k}` if `k + 1`
is an element of `A`, and to `A` otherwise. -/
def drop (k : ℕ) : Face n →o Face n :=
  ofProp (fun A i => i ≠ k + 1 ∧ (A.Has i ∨ (i ≤ k ∧ A.Has (k + 1))))
    (fun A => by
      obtain ⟨i, hi⟩ := A.exists_has
      have h (i : ℕ) : A.Has i → i < n + 1 := Has.lt
      by_cases h' : i = k + 1
      · exact ⟨0, by omega, by omega, Or.inr ⟨by omega, h' ▸ hi⟩⟩
      · exact ⟨i, hi.lt, h', Or.inl hi⟩)
    (fun A B h i => And.imp_right (Or.imp (Has.mono h) (And.imp_right (Has.mono h))))

theorem has_drop (k : ℕ) (A : Face n) (i : ℕ) :
    (drop k A).Has i ↔ i ≠ k + 1 ∧ (A.Has i ∨ (i ≤ k ∧ A.Has (k + 1))) := by
  rw [drop, has_ofProp]
  have h (i : ℕ) : A.Has i → i < n + 1 := Has.lt
  grind

/-- The monotone map `ρ_k : P[n + 1] → P[n]` which sends `A` to `σ_k(A) ∪ {0, …, k}` if `k + 1` is
an element of `A`, and to `σ_k(A)` otherwise. It is the composition of `c_(k + 1)` and `σ_k`. -/
def squash (k : Fin (n + 1)) : Face (n + 1) →o Face n := (map k.predAbove).comp (fill (k + 1))

theorem has_squash (k : Fin (n + 1)) (A : Face (n + 1)) (i : ℕ) :
    (squash k A).Has i ↔ (i ≤ k ∧ (A.Has i ∨ A.Has (k + 1))) ∨ (k < i ∧ A.Has (i + 1)) := by
  refine (has_map_predAbove k (fill (k + 1) A) i).trans ?_
  rw [has_fill, has_fill]
  grind

/-! ### Identities -/

/-- Proves an identity between compositions of the maps `δ_i`, `σ_i`, `c_k`, `ρ_k` and `e_k` by a
comparison of the elements of the values. -/
local macro "face_maps" : tactic =>
  `(tactic| (
    refine hom_ext_has fun A i => ?_
    simp only [OrderHom.comp_coe, Function.comp_apply, has_fill, has_drop, has_squash,
      has_map_succAbove, has_map_predAbove, OrderHom.id_coe, id_eq, Fin.val_succ, Fin.val_castSucc]
    grind))

section Simplicial

/-! The simplicial identities between `σ_j` and `δ_i`. The indices are compared as natural
numbers. -/

theorem degeneracy_comp_face_self (j : Fin (n + 1)) (i : Fin (n + 2))
    (h : (i : ℕ) = j ∨ (i : ℕ) = j + 1) :
    (map j.predAbove).comp (map i.succAbove) = OrderHom.id := by face_maps

theorem degeneracy_comp_face_of_gt (j : Fin (n + 2)) (i : Fin (n + 3)) (i' : Fin (n + 2))
    (j' : Fin (n + 1)) (h : (j : ℕ) + 1 < i) (hi : (i : ℕ) = i' + 1) (hj : (j : ℕ) = j') :
    (map j.predAbove).comp (map i.succAbove) = (map i'.succAbove).comp (map j'.predAbove) := by
  face_maps

theorem degeneracy_comp_face_of_lt (j : Fin (n + 2)) (i : Fin (n + 3)) (i' : Fin (n + 2))
    (j' : Fin (n + 1)) (h : (i : ℕ) < j) (hi : (i : ℕ) = i') (hj : (j : ℕ) = j' + 1) :
    (map j.predAbove).comp (map i.succAbove) = (map i'.succAbove).comp (map j'.predAbove) := by
  face_maps

end Simplicial

section Fill

/-- The identity `c_k ∘ c_k = c_k`. -/
theorem fill_comp_fill (k : ℕ) : (fill k).comp (fill k) = (fill k : Face n →o Face n) := by
  face_maps

/-- The identity `c_j ∘ c_k = c_k ∘ c_j`. -/
theorem fill_comm (j k : ℕ) :
    (fill j).comp (fill k) = ((fill k).comp (fill j) : Face n →o Face n) := by
  face_maps

/-- For `n < k` the map `c_k : P[n] → P[n]` is the identity. -/
theorem fill_eq_id {k : ℕ} (h : n < k) : (fill k : Face n →o Face n) = OrderHom.id := by
  refine hom_ext_has fun A i => ?_
  have h' := Has.lt (A := A) (i := k)
  simp only [has_fill, OrderHom.id_coe, id_eq]
  grind

/-- The identity `c_k ∘ σ_k ∘ c_k = c_k ∘ σ_k`. -/
theorem fill_comp_degeneracy_comp_fill (k : Fin (n + 1)) :
    ((fill k).comp (map k.predAbove)).comp (fill k) = (fill k).comp (map k.predAbove) := by
  face_maps

end Fill

section Squash

/-- The identity `ρ_k ∘ δ_(k + 1) = id`. -/
theorem squash_comp_succ (k : Fin (n + 1)) :
    (squash k).comp (map k.succ.succAbove) = OrderHom.id := by face_maps

/-- The identity `ρ_k ∘ δ_k = c_k`. -/
theorem squash_comp_castSucc (k : Fin (n + 1)) :
    (squash k).comp (map k.castSucc.succAbove) = fill k := by face_maps

/-- The identity `ρ_k ∘ δ_(k + 2) = e_k` for `k < n`. -/
theorem squash_comp_face (k : Fin (n + 1)) (i : Fin (n + 2)) (hi : (i : ℕ) = k + 2) :
    (squash k).comp (map i.succAbove) = drop k := by face_maps

/-- The identity `δ_(k + 1) ∘ ρ_k = e_k`. -/
theorem succ_comp_squash (k : Fin (n + 1)) :
    (map k.succ.succAbove).comp (squash k) = drop k := by face_maps

/-- The identity `ρ_k ∘ c_(j + 1) = c_j ∘ ρ_k` for `k < j`. -/
theorem squash_comp_fill_of_lt (k : Fin (n + 1)) {j : ℕ} (h : (k : ℕ) < j) :
    (squash k).comp (fill (j + 1)) = (fill j).comp (squash k) := by face_maps

/-- The identity `ρ_k ∘ c_(k + 1) = ρ_k`. -/
theorem squash_comp_fill_succ (k : Fin (n + 1)) :
    (squash k).comp (fill (k + 1)) = squash k := by face_maps

/-- The identity `ρ_k ∘ c_k = c_k ∘ ρ_k`. -/
theorem squash_comp_fill_self (k : Fin (n + 1)) :
    (squash k).comp (fill k) = (fill k).comp (squash k) := by face_maps

/-- The identity `ρ_k ∘ e_k = ρ_k`. -/
theorem squash_comp_drop (k : Fin (n + 1)) : (squash k).comp (drop k) = squash k := by face_maps

/-- The identity `σ_j ∘ ρ_k = ρ_(k - 1) ∘ σ_j` for `j < k`. -/
theorem degeneracy_comp_squash_of_lt (j : Fin (n + 1)) (k : Fin (n + 2)) (k' : Fin (n + 1))
    (h : (j : ℕ) < k) (hk : (k : ℕ) = k' + 1) :
    (map j.predAbove).comp (squash k) = (squash k').comp (map j.castSucc.predAbove) := by
  face_maps

/-- The identity `σ_j ∘ ρ_k = ρ_k ∘ σ_(j + 1)` for `k < j`. -/
theorem degeneracy_comp_squash_of_gt (j : Fin (n + 1)) (k : Fin (n + 2)) (k' : Fin (n + 1))
    (h : (k : ℕ) < j) (hk : (k : ℕ) = k') :
    (map j.predAbove).comp (squash k) = (squash k').comp (map j.succ.predAbove) := by
  face_maps

/-- The identity `e_k ∘ ρ_k = e_k ∘ σ_(k + 1)` for `k < n`. -/
theorem drop_comp_squash (k j : Fin (n + 1)) (h : (j : ℕ) = k + 1) :
    (drop k).comp (squash k) = (drop k).comp (map j.predAbove) := by face_maps

/-- The identity `ρ_k ∘ δ_i ∘ c_k = ρ_k ∘ δ_i` for `i < k`. -/
theorem squash_comp_face_comp_fill_self (k : Fin (n + 1)) (i : Fin (n + 2)) (h : (i : ℕ) < k) :
    ((squash k).comp (map i.succAbove)).comp (fill k) = (squash k).comp (map i.succAbove) := by
  face_maps

/-- The identity `ρ_k ∘ δ_i ∘ c_j = c_j ∘ ρ_k ∘ δ_i` for `i < k < j`. -/
theorem squash_comp_face_comp_fill_of_lt (k : Fin (n + 1)) (i : Fin (n + 2)) (h : (i : ℕ) < k)
    {j : ℕ} (hj : (k : ℕ) < j) :
    ((squash k).comp (map i.succAbove)).comp (fill j) =
      (fill j).comp ((squash k).comp (map i.succAbove)) := by
  face_maps

/-- The identity `ρ_k ∘ δ_i ∘ e_k = ρ_k ∘ δ_i` for `k + 1 < i`. -/
theorem squash_comp_face_comp_drop (k : Fin (n + 1)) (i : Fin (n + 2)) (h : (k : ℕ) + 1 < i) :
    ((squash k).comp (map i.succAbove)).comp (drop k) = (squash k).comp (map i.succAbove) := by
  face_maps

/-- The identity `ρ_k ∘ δ_i ∘ c_(k + 1) = ρ_k ∘ δ_i` for `k + 1 < i`. -/
theorem squash_comp_face_comp_fill_succ (k : Fin (n + 1)) (i : Fin (n + 2))
    (h : (k : ℕ) + 1 < i) :
    ((squash k).comp (map i.succAbove)).comp (fill (k + 1)) =
      (squash k).comp (map i.succAbove) := by
  face_maps

/-- The identity `ρ_k ∘ δ_i ∘ c_(j + 1) = c_j ∘ ρ_k ∘ δ_i` for `k < j` and `j + 1 < i`. -/
theorem squash_comp_face_comp_fill_of_gt (k : Fin (n + 1)) (i : Fin (n + 2)) {j : ℕ}
    (hj : (k : ℕ) < j) (hi : j + 1 < i) :
    ((squash k).comp (map i.succAbove)).comp (fill (j + 1)) =
      (fill j).comp ((squash k).comp (map i.succAbove)) := by
  face_maps

/-- The identity `c_j ∘ ρ_k ∘ δ_i ∘ c_j = c_j ∘ ρ_k ∘ δ_i` for `k + 1 < i ≤ j`. -/
theorem fill_comp_squash_comp_face_comp_fill (k : Fin (n + 1)) (i : Fin (n + 2))
    (h : (k : ℕ) + 1 < i) {j : ℕ} (hj : (i : ℕ) ≤ j) :
    ((fill j).comp ((squash k).comp (map i.succAbove))).comp (fill j) =
      (fill j).comp ((squash k).comp (map i.succAbove)) := by
  face_maps

end Squash

/-! ### The composition of all `c_k` -/

section Low

/-- The elements of `{0, …, max A}`. -/
theorem has_low_max (A : Face n) (i : ℕ) : (low (max A)).Has i ↔ ∃ j, i ≤ j ∧ A.Has j := by
  constructor
  · rintro ⟨hi, h⟩
    have h' : (⟨i, hi⟩ : Fin (n + 1)) ≤ max A := Finset.mem_Iic.mp h
    exact ⟨max A, h', (has_val _).mpr (max_mem A)⟩
  · rintro ⟨j, hij, hj⟩
    have h : (⟨j, hj.lt⟩ : Fin (n + 1)) ≤ max A := le_max hj.2
    exact ⟨lt_of_le_of_lt hij hj.lt, Finset.mem_Iic.mpr (le_trans (Fin.mk_le_mk.mpr hij) h)⟩

/-- The maps `c_k` do not change the maximum: `{0, …, max c_k(A)} = {0, …, max A}`. -/
theorem low_comp_max_comp_fill (k : ℕ) :
    (low.comp max).comp (fill k) = (low.comp max : Face n →o Face n) := by
  refine hom_ext_has fun A i => ?_
  simp only [OrderHom.comp_coe, Function.comp_apply, has_low_max, has_fill]
  grind

/-- The composition `c_(m - 1) ∘ ⋯ ∘ c_0`. -/
def fillBelow : ℕ → (Face n →o Face n)
  | 0 => OrderHom.id
  | m + 1 => (fill m).comp (fillBelow m)

theorem has_fillBelow (m : ℕ) (A : Face n) (i : ℕ) :
    (fillBelow m A).Has i ↔ A.Has i ∨ ∃ k, k < m ∧ i ≤ k ∧ A.Has k := by
  induction m generalizing i with
  | zero => simp [fillBelow]
  | succ m ih =>
    refine (has_fill m (fillBelow m A) i).trans ?_
    rw [ih, ih]
    constructor
    · grind
    · rintro (h | ⟨k, hk, hik, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | rfl
        · exact Or.inl (Or.inr ⟨k, h', hik, h⟩)
        · exact Or.inr ⟨hik, Or.inl h⟩

/-- The composition of all maps `c_k` is the map `A ↦ {0, …, max A}`. -/
theorem fillBelow_eq : fillBelow (n + 1) = (low.comp max : Face n →o Face n) := by
  refine hom_ext_has fun A i => ?_
  refine (has_fillBelow (n + 1) A i).trans (Iff.trans ?_ (has_low_max A i).symm)
  constructor
  · rintro (h | ⟨k, -, hik, h⟩)
    · exact ⟨i, le_rfl, h⟩
    · exact ⟨k, hik, h⟩
  · rintro ⟨k, hik, h⟩
    exact Or.inr ⟨k, h.lt, hik, h⟩

end Low

end GlobalResolutions.KanEx.Face
