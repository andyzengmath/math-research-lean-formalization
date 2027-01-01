module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Data.List.OfFn
import Mathlib.Data.Bool.Count

@[expose] public section

/-!
# Shuffle paths

A `(q, p)`-shuffle path runs through the grid `[q] × [p]` from `(0, 0)` to `(q, p)` and
increases exactly one coordinate at each step. The first coordinate is the parameter
direction, the second one the base direction. Reading the two coordinates at the
successive vertices gives order-preserving maps `[p + q] ⟶ [q]` and `[p + q] ⟶ [p]`.
In the prism operators of Section 9 they insert the degeneracies, and the sign is given by
the number of pairs of a base step and a later parameter step.

The permutations in `Kernel.Bar.BlockShuffle q p`, which increase on each of two blocks, describe
the same data. The first block lists the positions of the parameter steps and the second one the
positions of the base steps. They are used for wedge products, and the two types are not compared
in Lean.

* `ShufflePath q p` is the finite type of paths, recorded by the words of their steps.
* `ShufflePath.param` and `ShufflePath.base` are the two coordinates of the vertices.
* `ShufflePath.inv` is the number of inversions.
* `ShufflePath.step` says that each step increases exactly one coordinate by one.
* `ShufflePath.existsUnique` recovers a path from its coordinates, and
  `ShufflePath.card_eq_choose` counts the paths.
* `ShufflePath.exists_param_step` and `ShufflePath.exists_base_step` find the step at which a
  coordinate passes from `j` to `j + 1`, while the other coordinate is fixed.
* `ShufflePath.words` lists the words of the paths by recursion on the first step, and
  `ShufflePath.sum_word` turns a sum over the paths into a sum over the words.
* `ShufflePath.single` lists the paths with one parameter step. The path with `i` base steps in
  front of the parameter step has `i` inversions.
-/

open CategoryTheory Finset
open scoped Simplicial

namespace GlobalResolutions

/-- A path in the grid `[q] × [p]` from `(0, 0)` to `(q, p)`, each step of which increases
exactly one coordinate by one. It is given by the word of its steps. The letter `true` is a
parameter step, which increases the first coordinate, and the letter `false` is a base
step, which increases the second coordinate. -/
@[ext] structure ShufflePath (q p : ℕ) where
  /-- The steps in their order. -/
  word : List Bool
  /-- There are `q` parameter steps. -/
  count_true : word.count true = q
  /-- There are `p` base steps. -/
  count_false : word.count false = p
  deriving DecidableEq

namespace ShufflePath

/-! ## Coordinates of the vertices -/

section Coordinates

variable {q p : ℕ} (γ : ShufflePath q p)

theorem length_word : γ.word.length = p + q := by
  rw [← List.count_true_add_count_false, γ.count_true, γ.count_false, add_comm]

/-- The first coordinates of the vertices. At the vertex `k` this is the number of parameter
steps among the first `k` steps. -/
def param : ⦋p + q⦌ ⟶ ⦋q⦌ :=
  SimplexCategory.mkHom
    { toFun k := ⟨(γ.word.take k).count true, Nat.lt_succ_of_le
        (((List.take_sublist _ _).count_le _).trans_eq γ.count_true)⟩
      monotone' := fun _ _ h => (List.take_sublist_take_left h).count_le _ }

/-- The second coordinates of the vertices. At the vertex `k` this is the number of base
steps among the first `k` steps. -/
def base : ⦋p + q⦌ ⟶ ⦋p⦌ :=
  SimplexCategory.mkHom
    { toFun k := ⟨(γ.word.take k).count false, Nat.lt_succ_of_le
        (((List.take_sublist _ _).count_le _).trans_eq γ.count_false)⟩
      monotone' := fun _ _ h => (List.take_sublist_take_left h).count_le _ }

theorem param_val (k : Fin (p + q + 1)) :
    (γ.param.toOrderHom k).val = (γ.word.take k.val).count true := rfl

theorem base_val (k : Fin (p + q + 1)) :
    (γ.base.toOrderHom k).val = (γ.word.take k.val).count false := rfl

/-- After `k` steps the coordinates add up to `k`. -/
theorem param_add_base (k : Fin (p + q + 1)) :
    (γ.param.toOrderHom k).val + (γ.base.toOrderHom k).val = k.val := by
  rw [param_val, base_val, List.count_true_add_count_false, List.length_take, γ.length_word]
  omega

theorem param_zero : γ.param.toOrderHom 0 = 0 :=
  Fin.ext (by have := γ.param_add_base 0; simp only [Fin.val_zero] at *; omega)

theorem base_zero : γ.base.toOrderHom 0 = 0 :=
  Fin.ext (by have := γ.param_add_base 0; simp only [Fin.val_zero] at *; omega)

theorem param_last : γ.param.toOrderHom (Fin.last (p + q)) = Fin.last q := by
  apply Fin.ext
  have h := γ.param_add_base (Fin.last (p + q))
  have ha : (γ.param.toOrderHom (Fin.last (p + q))).val < q + 1 := Fin.isLt _
  have hb : (γ.base.toOrderHom (Fin.last (p + q))).val < p + 1 := Fin.isLt _
  simp only [Fin.val_last] at *
  omega

theorem base_last : γ.base.toOrderHom (Fin.last (p + q)) = Fin.last p := by
  apply Fin.ext
  have h := γ.param_add_base (Fin.last (p + q))
  have ha : (γ.param.toOrderHom (Fin.last (p + q))).val < q + 1 := Fin.isLt _
  have hb : (γ.base.toOrderHom (Fin.last (p + q))).val < p + 1 := Fin.isLt _
  simp only [Fin.val_last] at *
  omega

/-- Each step increases one coordinate by one and leaves the other one fixed. -/
theorem step (i : Fin (p + q)) :
    ((γ.param.toOrderHom i.succ).val = (γ.param.toOrderHom i.castSucc).val + 1 ∧
        γ.base.toOrderHom i.succ = γ.base.toOrderHom i.castSucc) ∨
      (γ.param.toOrderHom i.succ = γ.param.toOrderHom i.castSucc ∧
        (γ.base.toOrderHom i.succ).val = (γ.base.toOrderHom i.castSucc).val + 1) := by
  have h₀ := γ.param_add_base i.castSucc
  have h₁ := γ.param_add_base i.succ
  have ha : (γ.param.toOrderHom i.castSucc).val ≤ (γ.param.toOrderHom i.succ).val :=
    γ.param.toOrderHom.monotone i.castSucc_le_succ
  have hb : (γ.base.toOrderHom i.castSucc).val ≤ (γ.base.toOrderHom i.succ).val :=
    γ.base.toOrderHom.monotone i.castSucc_le_succ
  rw [Fin.val_castSucc] at h₀
  rw [Fin.val_succ] at h₁
  rcases Nat.lt_or_ge (γ.param.toOrderHom i.castSucc).val (γ.param.toOrderHom i.succ).val with h | h
  · exact Or.inl ⟨by omega, Fin.ext (by omega)⟩
  · exact Or.inr ⟨Fin.ext (by omega), by omega⟩

/-- A path is determined by the first coordinates of its vertices. -/
theorem param_injective : Function.Injective (param : ShufflePath q p → (⦋p + q⦌ ⟶ ⦋q⦌)) := by
  intro γ γ' h
  apply ShufflePath.ext
  have hl : γ.word.length = γ'.word.length := by rw [length_word, length_word]
  have count (k : ℕ) (hk : k ≤ p + q) :
      (γ.word.take k).count true = (γ'.word.take k).count true :=
    congrArg (fun f => (f.toOrderHom (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (p + q + 1))).val) h
  refine List.ext_getElem hl fun i hi hi' => ?_
  have h₀ := count i (by rw [← γ.length_word]; omega)
  have h₁ := count (i + 1) (by rw [← γ.length_word]; omega)
  rw [List.take_succ_eq_append_getElem hi, List.take_succ_eq_append_getElem hi',
    List.count_append, List.count_append, h₀] at h₁
  cases hx : γ.word[i] <;> cases hy : γ'.word[i] <;> simp_all

/-- Two order-preserving maps whose sum at `k` is `k` are the coordinates of exactly one
path. -/
theorem existsUnique (a : ⦋p + q⦌ ⟶ ⦋q⦌) (b : ⦋p + q⦌ ⟶ ⦋p⦌)
    (h : ∀ k : Fin (p + q + 1), (a.toOrderHom k).val + (b.toOrderHom k).val = k.val) :
    ∃! γ : ShufflePath q p, γ.param = a ∧ γ.base = b := by
  let w : List Bool := List.ofFn fun i : Fin (p + q) =>
    decide ((a.toOrderHom i.castSucc).val < (a.toOrderHom i.succ).val)
  have hw : w.length = p + q := List.length_ofFn
  have count (k : ℕ) (hk : k < p + q + 1) :
      (w.take k).count true = (a.toOrderHom (⟨k, hk⟩ : Fin (p + q + 1))).val := by
    induction k with
    | zero =>
      have := h ⟨0, hk⟩
      rw [List.take_zero, List.count_nil]
      simp only at this
      omega
    | succ k ih =>
      have hk' : k < w.length := by omega
      have h₀ := h ⟨k, by omega⟩
      have h₁ := h ⟨k + 1, hk⟩
      have hle : (⟨k, by omega⟩ : Fin (p + q + 1)) ≤ ⟨k + 1, hk⟩ := Nat.le_succ k
      have ha : (a.toOrderHom (⟨k, by omega⟩ : Fin (p + q + 1))).val ≤
        (a.toOrderHom (⟨k + 1, hk⟩ : Fin (p + q + 1))).val := a.toOrderHom.monotone hle
      have hb : (b.toOrderHom (⟨k, by omega⟩ : Fin (p + q + 1))).val ≤
        (b.toOrderHom (⟨k + 1, hk⟩ : Fin (p + q + 1))).val := b.toOrderHom.monotone hle
      have hget : w[k] = decide ((a.toOrderHom (⟨k, by omega⟩ : Fin (p + q + 1))).val <
          (a.toOrderHom (⟨k + 1, hk⟩ : Fin (p + q + 1))).val) := List.getElem_ofFn ..
      rw [List.take_succ_eq_append_getElem hk', List.count_append, ih (by omega), hget]
      simp only at h₀ h₁
      rcases Nat.lt_or_ge (a.toOrderHom (⟨k, by omega⟩ : Fin (p + q + 1))).val
        (a.toOrderHom (⟨k + 1, hk⟩ : Fin (p + q + 1))).val with hlt | hge
      · rw [decide_eq_true hlt, List.count_singleton_self]
        omega
      · rw [decide_eq_false (by omega), List.count_singleton, ite_eq_right (by simp)]
        omega
  have hlast := h ⟨p + q, Nat.lt_succ_self _⟩
  have ha : (a.toOrderHom (⟨p + q, Nat.lt_succ_self _⟩ : Fin (p + q + 1))).val < q + 1 :=
    Fin.isLt _
  have hb : (b.toOrderHom (⟨p + q, Nat.lt_succ_self _⟩ : Fin (p + q + 1))).val < p + 1 :=
    Fin.isLt _
  have htotal := count (p + q) (Nat.lt_succ_self _)
  rw [List.take_of_length_le hw.le] at htotal
  have hsum := List.count_true_add_count_false w
  simp only at hlast
  let γ : ShufflePath q p := ⟨w, by omega, by omega⟩
  have hparam : γ.param = a := by
    ext k
    exact count k.val k.isLt
  have hbase : γ.base = b := by
    ext k
    have h₀ := γ.param_add_base k
    have h₁ := h k
    have h₂ : (γ.param.toOrderHom k).val = (a.toOrderHom k).val := count k.val k.isLt
    change (γ.base.toOrderHom k).val = (b.toOrderHom k).val
    omega
  exact ⟨γ, ⟨hparam, hbase⟩, fun γ' hγ' => param_injective (hγ'.1.trans hparam.symm)⟩

private theorem exists_crossing {n j : ℕ} (f : Fin (n + 1) → ℕ) (h₀ : f 0 ≤ j)
    (h₁ : j < f (Fin.last n)) : ∃ i : Fin n, f i.castSucc ≤ j ∧ j < f i.succ := by
  by_contra h
  push Not at h
  have all (k : Fin (n + 1)) : f k ≤ j := by
    induction k using Fin.induction with
    | zero => exact h₀
    | succ i ih => exact h i ih
  exact (all (Fin.last n)).not_gt h₁

/-- The first coordinate passes from `j` to `j + 1` at a parameter step, which leaves the second
coordinate fixed. -/
theorem exists_param_step {j : ℕ} (hj : j < q) :
    ∃ i : Fin (p + q), (γ.param.toOrderHom i.castSucc).val = j ∧
      (γ.param.toOrderHom i.succ).val = j + 1 ∧
      γ.base.toOrderHom i.castSucc = γ.base.toOrderHom i.succ := by
  obtain ⟨i, hi, hi'⟩ := exists_crossing (fun k => (γ.param.toOrderHom k).val) (j := j)
    (by simp only [γ.param_zero, Fin.val_zero, Nat.zero_le])
    (by simpa only [γ.param_last, Fin.val_last] using hj)
  rcases γ.step i with ⟨h, h'⟩ | ⟨h, -⟩
  · exact ⟨i, by omega, by omega, h'.symm⟩
  · rw [h] at hi'
    omega

/-- The second coordinate passes from `j` to `j + 1` at a base step, which leaves the first
coordinate fixed. -/
theorem exists_base_step {j : ℕ} (hj : j < p) :
    ∃ i : Fin (p + q), (γ.base.toOrderHom i.castSucc).val = j ∧
      (γ.base.toOrderHom i.succ).val = j + 1 ∧
      γ.param.toOrderHom i.castSucc = γ.param.toOrderHom i.succ := by
  obtain ⟨i, hi, hi'⟩ := exists_crossing (fun k => (γ.base.toOrderHom k).val) (j := j)
    (by simp only [γ.base_zero, Fin.val_zero, Nat.zero_le])
    (by simpa only [γ.base_last, Fin.val_last] using hj)
  rcases γ.step i with ⟨-, h⟩ | ⟨h, h'⟩
  · rw [h] at hi'
    omega
  · exact ⟨i, by omega, by omega, h.symm⟩

end Coordinates

/-! ## Inversions -/

/-- The number of pairs of a base step and a later parameter step in a word. -/
def inversions (w : List Bool) : ℕ :=
  #{z : Fin w.length × Fin w.length | z.1 < z.2 ∧ w.get z.1 = false ∧ w.get z.2 = true}

/-- The number of pairs consisting of a base step of the path and a later parameter step. -/
def inv {q p : ℕ} (γ : ShufflePath q p) : ℕ := inversions γ.word

theorem inversions_nil : inversions [] = 0 := rfl

private theorem count_eq_sum (w : List Bool) :
    w.count true = ∑ i : Fin w.length, if w.get i = true then 1 else 0 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.count_cons, ih]
    cases b <;> simp [add_comm]

private theorem inversions_cons (b : Bool) (w : List Bool) :
    inversions (b :: w) = (if b then 0 else w.count true) + inversions w := by
  have expand (w : List Bool) : inversions w = ∑ i : Fin w.length, ∑ j : Fin w.length,
      if i < j ∧ w.get i = false ∧ w.get j = true then 1 else 0 := by
    rw [inversions, card_filter, Fintype.sum_prod_type]
  simp only [expand, count_eq_sum, List.length_cons, Fin.sum_univ_succ]
  cases b <;> simp

/-- A first parameter step creates no inversion. -/
theorem inversions_true (w : List Bool) : inversions (true :: w) = inversions w := by
  rw [inversions_cons, ite_eq_left rfl, zero_add]

/-- A first base step forms an inversion with every parameter step. -/
theorem inversions_false (w : List Bool) :
    inversions (false :: w) = w.count true + inversions w := by
  rw [inversions_cons, ite_eq_right Bool.false_ne_true]

/-! ## Paths without parameter steps -/

/-- In parameter dimension zero there is only the path along the base direction. -/
instance {p : ℕ} : Unique (ShufflePath 0 p) where
  default := ⟨List.replicate p false, by simp [List.count_replicate], by simp⟩
  uniq _ := param_injective (SimplexCategory.isTerminalZero.hom_ext _ _)

theorem base_of_zero {p : ℕ} (γ : ShufflePath 0 p) : γ.base = 𝟙 ⦋p⦌ := by
  ext k
  have h := γ.param_add_base k
  have h₀ : (γ.param.toOrderHom k).val < 0 + 1 := Fin.isLt _
  change (γ.base.toOrderHom k).val = k.val
  omega

theorem inv_of_zero {p : ℕ} (γ : ShufflePath 0 p) : γ.inv = 0 := by
  rw [inv, inversions, card_eq_zero, filter_eq_empty_iff]
  rintro z - ⟨-, -, h⟩
  exact List.count_eq_zero.mp γ.count_true (h ▸ List.get_mem _ _)

/-! ## Sums over the paths by the first step -/

/-- The words of the `(q, p)`-shuffle paths, by recursion on the first step. -/
def words : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | q + 1, 0 => (words q 0).map ⟨List.cons true, List.cons_injective⟩
  | 0, p + 1 => (words 0 p).map ⟨List.cons false, List.cons_injective⟩
  | q + 1, p + 1 => (words q (p + 1)).map ⟨List.cons true, List.cons_injective⟩ ∪
      (words (q + 1) p).map ⟨List.cons false, List.cons_injective⟩

theorem mem_words {q p : ℕ} {w : List Bool} :
    w ∈ words q p ↔ w.count true = q ∧ w.count false = p := by
  induction w generalizing q p with
  | nil => cases q <;> cases p <;> simp [words]
  | cons b w ih => cases b <;> cases q <;> cases p <;> simp [words, ih]

/-- The paths correspond to the words listed in `words`. -/
def equivWords (q p : ℕ) : ShufflePath q p ≃ words q p where
  toFun γ := ⟨γ.word, mem_words.mpr ⟨γ.count_true, γ.count_false⟩⟩
  invFun w := ⟨w.1, (mem_words.mp w.2).1, (mem_words.mp w.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {q p : ℕ} : Fintype (ShufflePath q p) := Fintype.ofEquiv _ (equivWords q p).symm

section Sums

variable {A : Type*} [AddCommMonoid A] (F : List Bool → A)

theorem sum_word (q p : ℕ) : ∑ γ : ShufflePath q p, F γ.word = ∑ w ∈ words q p, F w :=
  (Fintype.sum_equiv (equivWords q p) _ (fun w => F w.1) fun _ => rfl).trans
    (sum_coe_sort (words q p) F)

theorem sum_words_zero_zero : ∑ w ∈ words 0 0, F w = F [] := by
  rw [words, sum_singleton]

theorem sum_words_succ_zero (q : ℕ) :
    ∑ w ∈ words (q + 1) 0, F w = ∑ w ∈ words q 0, F (true :: w) := by
  rw [words, sum_map]
  rfl

theorem sum_words_zero_succ (p : ℕ) :
    ∑ w ∈ words 0 (p + 1), F w = ∑ w ∈ words 0 p, F (false :: w) := by
  rw [words, sum_map]
  rfl

theorem sum_words_succ_succ (q p : ℕ) :
    ∑ w ∈ words (q + 1) (p + 1), F w =
      ∑ w ∈ words q (p + 1), F (true :: w) + ∑ w ∈ words (q + 1) p, F (false :: w) := by
  rw [words, sum_union, sum_map, sum_map]
  · rfl
  · simp [disjoint_left]

end Sums

/-- There are `p + q` choose `q` shuffle paths. -/
theorem card_eq_choose (q p : ℕ) : Fintype.card (ShufflePath q p) = (p + q).choose q := by
  have h (q p : ℕ) : #(words q p) = (p + q).choose q := by
    induction q generalizing p with
    | zero =>
      induction p with
      | zero => simp [words]
      | succ p ih => rw [words, card_map, ih, Nat.choose_zero_right, Nat.choose_zero_right]
    | succ q ihq =>
      induction p with
      | zero =>
        rw [words, card_map, ihq, Nat.zero_add, Nat.zero_add, Nat.choose_self, Nat.choose_self]
      | succ p ihp =>
        rw [card_eq_sum_ones, sum_words_succ_succ, ← card_eq_sum_ones, ← card_eq_sum_ones, ihq,
          ihp, show p + 1 + (q + 1) = p + 1 + q + 1 by omega, Nat.choose_succ_succ,
          show p + (q + 1) = p + 1 + q by omega]
  rw [Fintype.card_congr (equivWords q p), Fintype.card_coe, h]

/-! ## Paths with one parameter step -/

/-- The path with one parameter step, which comes after `i` base steps. -/
def single {p : ℕ} (i : Fin (p + 1)) : ShufflePath 1 p where
  word := List.replicate i.val false ++ true :: List.replicate (p - i.val) false
  count_true := by simp [List.count_replicate]
  count_false := by
    have := i.isLt
    simp
    omega

theorem inv_single {p : ℕ} (i : Fin (p + 1)) : (single i).inv = i.val := by
  have tail (m : ℕ) : inversions (List.replicate m false) = 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ, inversions_false, ih, List.count_replicate]
      rfl
  have key (n m : ℕ) :
      inversions (List.replicate n false ++ true :: List.replicate m false) = n := by
    induction n with
    | zero => rw [List.replicate_zero, List.nil_append, inversions_true, tail]
    | succ n ih =>
      rw [List.replicate_succ, List.cons_append, inversions_false, ih]
      simp [List.count_replicate, add_comm]
  exact key _ _

/-- The parameter is zero through the vertex `i` and one thereafter. -/
theorem param_single {p : ℕ} (i : Fin (p + 1)) (k : Fin (p + 1 + 1)) :
    ((single i).param.toOrderHom k).val = if k.val ≤ i.val then 0 else 1 := by
  rw [param_val, single, List.take_append, List.count_append, List.take_replicate,
    List.count_replicate, ite_eq_right (by simp), zero_add, List.length_replicate]
  split_ifs with h
  · rw [Nat.sub_eq_zero_of_le h, List.take_zero, List.count_nil]
  · obtain ⟨m, hm⟩ : ∃ m, k.val - i.val = m + 1 := ⟨k.val - i.val - 1, by omega⟩
    rw [hm, List.take_succ_cons, List.count_cons_self, List.take_replicate, List.count_replicate]
    rfl

/-- The base vertex `i` is repeated at the parameter step. -/
theorem base_single {p : ℕ} (i : Fin (p + 1)) : (single i).base = SimplexCategory.σ i := by
  ext k
  change Fin (p + 1 + 1) at k
  have h := (single i).param_add_base k
  rw [param_single] at h
  change ((single i).base.toOrderHom k).val = (i.predAbove k).val
  by_cases hk : i.castSucc < k
  · rw [Fin.predAbove_of_castSucc_lt _ _ hk, Fin.val_pred]
    rw [Fin.lt_def, Fin.val_castSucc] at hk
    rw [ite_eq_right (by omega)] at h
    omega
  · rw [Fin.predAbove_of_le_castSucc _ _ (le_of_not_gt hk), Fin.coe_castPred]
    rw [Fin.lt_def, Fin.val_castSucc] at hk
    rw [ite_eq_left (by omega)] at h
    omega

theorem single_bijective (p : ℕ) : Function.Bijective (single (p := p)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j h => Fin.ext ?_, ?_⟩
  · rw [← inv_single i, h, inv_single]
  · rw [Fintype.card_fin, card_eq_choose, Nat.choose_one_right]

/-- A sum over the paths with one parameter step runs over the position of this step. -/
theorem sum_single {A : Type*} [AddCommMonoid A] {p : ℕ} (F : ShufflePath 1 p → A) :
    ∑ γ, F γ = ∑ i : Fin (p + 1), F (single i) :=
  ((single_bijective p).sum_comp F).symm

end ShufflePath

end GlobalResolutions
