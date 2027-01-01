module

public import GlobalResolutions.Convolution
public import GlobalResolutions.ShufflePaths
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Signed sums over the shuffles of two sequences

An `n`-simplex of a product of two standard simplices is a sequence of `n + 1` pairs of vertices,
and the identities of the higher prism operators can be checked on such sequences. Here they are
proved for an arbitrary function `φ` on lists with values in an abelian group. The sequences are
the nonempty lists, and the value of `φ` on the empty list is never used.

Let `x` and `y` be sequences with `q + 1` and `p + 1` entries. Every `(q, p)`-shuffle path
combines them into a sequence of `p + q + 1` pairs, and `shuffleSum φ x y` is the sum of the
values of `φ` on these sequences, with the sign given by the inversions of the path. It is
defined by recursion on the first step, and `shuffleSum_ofFn` identifies it with the sum over
the paths.

* `innerFaces φ` is the alternating sum of the values of `φ` over the deletions of one interior
  entry. `shuffleSum_innerFaces` says that the inner boundary of the shuffles of `x` and `y`
  consists of the shuffles of the inner faces of `x` with `y` and, with the sign `(-1) ^ q`, of
  the shuffles of `x` with the inner faces of `y`. The faces which cut a corner of a path cancel
  in pairs.
* `lowerFaces φ` is the alternating sum over the deletions of one entry other than the last one.
  It is used for the proof of `shuffleSum_innerFaces`.
* `cutSum ψ` is the sum of `ψ` over all ways to cut a sequence at one of its entries, which
  then belongs to both pieces. `shuffleSum_cutSum` says that a path which is cut at a vertex is
  the same as a pair of shorter paths. If the second piece has `b` parameter steps and the first
  one has `p₀` base steps, then the sign is `(-1) ^ (b * p₀)`.
* `lowerFaces_ofFn`, `innerFaces_ofFn` and `cutSum_ofFn` compute these sums for a sequence which
  is given by a function on `Fin (n + 1)`.

The identities are proved by induction on the first step (`shuffleSum_cons`, `shuffle_induction`).
If a path starts at `(v, w)`, then the rest of the path is a shuffle path for two sequences of
which one is shorter by one entry, and `φ` is replaced by `fun l => φ ((v, w) :: l)`. The first
entry of the rest is an interior entry of the whole sequence. Hence this induction does not work
for the inner faces alone, but it works for all faces except the last one
(`shuffleSum_lowerFaces`). The inner faces of a sequence are, up to the sign, the faces of its tail
in the sum `lowerFaces`, and `shuffleSum_innerFaces` follows from this.
-/

open CategoryTheory Finset
open scoped Simplicial

namespace GlobalResolutions.Shuffle

variable {V W A : Type*} [AddCommGroup A]

/-! ## Faces of a sequence -/

/-- The alternating sum of the values of `φ` on the lists which arise by the deletion of one entry
other than the last one. The deletion of the entry with index `i` has the sign `(-1) ^ i`. The sum
is empty for a list with one entry. -/
def lowerFaces (φ : List V → A) : List V → A
  | [] => 0
  | [_] => 0
  | v :: w :: l => φ (w :: l) - lowerFaces (fun l' => φ (v :: l')) (w :: l)

/-- The alternating sum of the values of `φ` over the deletions of the interior entries. The
deletion of the entry with index `i` has the sign `(-1) ^ i`. -/
def innerFaces (φ : List V → A) : List V → A
  | [] => 0
  | v :: l => -lowerFaces (fun l' => φ (v :: l')) l

@[simp] theorem lowerFaces_nil (φ : List V → A) : lowerFaces φ [] = 0 := rfl

@[simp] theorem lowerFaces_singleton (φ : List V → A) (v : V) : lowerFaces φ [v] = 0 := rfl

theorem lowerFaces_cons (φ : List V → A) (v : V) {l : List V} (h : l ≠ []) :
    lowerFaces φ (v :: l) = φ l - lowerFaces (fun l' => φ (v :: l')) l := by
  cases l with
  | nil => exact absurd rfl h
  | cons => rfl

theorem lowerFaces_cons_of_nil {φ : List V → A} (h : φ [] = 0) (v : V) (l : List V) :
    lowerFaces φ (v :: l) = φ l - lowerFaces (fun l' => φ (v :: l')) l := by
  cases l with
  | nil => simp [h]
  | cons => rfl

/-- The sum only involves the values on sequences with one entry less. -/
theorem lowerFaces_congr {φ ψ : List V → A} {l : List V}
    (h : ∀ l' : List V, l' ≠ [] → l'.length + 1 = l.length → φ l' = ψ l') :
    lowerFaces φ l = lowerFaces ψ l := by
  induction l generalizing φ ψ with
  | nil => rfl
  | cons v l ih =>
    cases l with
    | nil => rfl
    | cons w l =>
      rw [lowerFaces_cons _ _ (List.cons_ne_nil w l), lowerFaces_cons _ _ (List.cons_ne_nil w l),
        h _ (List.cons_ne_nil w l) rfl]
      congr 1
      refine ih fun l' _ hl => h _ (List.cons_ne_nil v l') ?_
      simpa using hl

theorem lowerFaces_add (φ ψ : List V → A) (l : List V) :
    lowerFaces (fun l' => φ l' + ψ l') l = lowerFaces φ l + lowerFaces ψ l := by
  induction l generalizing φ ψ with
  | nil => simp
  | cons v l ih =>
    cases l with
    | nil => simp
    | cons w l =>
      simp only [lowerFaces_cons _ _ (List.cons_ne_nil w l), ih]
      abel

theorem lowerFaces_zsmul (z : ℤ) (φ : List V → A) (l : List V) :
    lowerFaces (fun l' => z • φ l') l = z • lowerFaces φ l := by
  induction l generalizing φ with
  | nil => simp
  | cons v l ih =>
    cases l with
    | nil => simp
    | cons w l => simp only [lowerFaces_cons _ _ (List.cons_ne_nil w l), ih, smul_sub]

@[simp] theorem lowerFaces_zero (l : List V) : lowerFaces (fun _ => (0 : A)) l = 0 := by
  simpa using lowerFaces_zsmul 0 (fun _ => (0 : A)) l

@[simp] theorem innerFaces_nil (φ : List V → A) : innerFaces φ [] = 0 := rfl

theorem innerFaces_cons (φ : List V → A) (v : V) (l : List V) :
    innerFaces φ (v :: l) = -lowerFaces (fun l' => φ (v :: l')) l := rfl

@[simp] theorem innerFaces_zero (l : List V) : innerFaces (fun _ => (0 : A)) l = 0 := by
  cases l with
  | nil => rfl
  | cons v l => rw [innerFaces_cons, lowerFaces_zero, neg_zero]

/-- The face of index `i` deletes the entry `g i`. The last entry `g n` is kept. -/
theorem lowerFaces_ofFn (φ : List V → A) {n : ℕ} (g : Fin (n + 1) → V) :
    lowerFaces φ (List.ofFn g) =
      ∑ i : Fin n, (-1 : ℤ) ^ i.val • φ (List.ofFn fun k => g (i.castSucc.succAbove k)) := by
  induction n generalizing φ with
  | zero => simp [List.ofFn_succ]
  | succ n ih =>
    have hne : List.ofFn (fun i : Fin (n + 1) => g i.succ) ≠ [] := by simp [List.ofFn_succ]
    rw [List.ofFn_succ, lowerFaces_cons _ _ hne, ih, Fin.sum_univ_succ, sub_eq_add_neg,
      ← sum_neg_distrib]
    congr 1
    · simp
    · refine Fintype.sum_congr _ _ fun i => ?_
      have hs : i.succ.castSucc = i.castSucc.succ := rfl
      rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, List.ofFn_succ (n := n), hs]
      simp only [Fin.succ_succAbove_succ]
      rw [Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero _)]

/-- A sequence with one entry has no inner faces. -/
theorem innerFaces_ofFn_one (φ : List V → A) (g : Fin 1 → V) :
    innerFaces φ (List.ofFn g) = 0 := by
  rw [List.ofFn_succ, List.ofFn_zero, innerFaces_cons, lowerFaces_nil, neg_zero]

/-- The summand of index `i : Fin n` deletes the entry `g (i + 1)`. -/
theorem innerFaces_ofFn (φ : List V → A) {n : ℕ} (g : Fin (n + 2) → V) :
    innerFaces φ (List.ofFn g) =
      Prism.inner fun i : Fin n => φ (List.ofFn fun k => g (i.castSucc.succ.succAbove k)) := by
  rw [List.ofFn_succ, innerFaces_cons, lowerFaces_ofFn, ← sum_neg_distrib, Prism.inner]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [pow_succ, mul_neg_one, neg_smul, List.ofFn_succ (n := n)]
  simp only [Fin.succ_succAbove_succ]
  rw [Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero _)]

/-! ## Cuts of a sequence -/

/-- The sum of `ψ` over all ways to cut a sequence at one of its entries. This entry is the
last one of the first piece and the first one of the second piece. -/
def cutSum (ψ : List V → List V → A) : List V → A
  | [] => 0
  | v :: l => ψ [v] (v :: l) + cutSum (fun l₁ l₂ => ψ (v :: l₁) l₂) l

@[simp] theorem cutSum_nil (ψ : List V → List V → A) : cutSum ψ [] = 0 := rfl

theorem cutSum_cons (ψ : List V → List V → A) (v : V) (l : List V) :
    cutSum ψ (v :: l) = ψ [v] (v :: l) + cutSum (fun l₁ l₂ => ψ (v :: l₁) l₂) l := rfl

/-- The sum only involves nonempty pieces whose numbers of entries add up to one more than the
number of entries of the sequence. -/
theorem cutSum_congr {ψ ψ' : List V → List V → A} {l : List V}
    (h : ∀ l₁ l₂ : List V, l₁ ≠ [] → l₂ ≠ [] → l₁.length + l₂.length = l.length + 1 →
      ψ l₁ l₂ = ψ' l₁ l₂) :
    cutSum ψ l = cutSum ψ' l := by
  induction l generalizing ψ ψ' with
  | nil => rfl
  | cons v l ih =>
    rw [cutSum_cons, cutSum_cons, h [v] (v :: l) (by simp) (by simp) (by simp; omega)]
    congr 1
    refine ih fun l₁ l₂ _ h₂ hl => h _ _ (by simp) h₂ ?_
    simp only [List.length_cons]
    omega

theorem cutSum_add (ψ ψ' : List V → List V → A) (l : List V) :
    cutSum (fun l₁ l₂ => ψ l₁ l₂ + ψ' l₁ l₂) l = cutSum ψ l + cutSum ψ' l := by
  induction l generalizing ψ ψ' with
  | nil => simp
  | cons v l ih =>
    simp only [cutSum_cons, ih]
    abel

theorem cutSum_zsmul (z : ℤ) (ψ : List V → List V → A) (l : List V) :
    cutSum (fun l₁ l₂ => z • ψ l₁ l₂) l = z • cutSum ψ l := by
  induction l generalizing ψ with
  | nil => simp
  | cons v l ih => simp only [cutSum_cons, ih, smul_add]

@[simp] theorem cutSum_zero (l : List V) : cutSum (fun _ _ => (0 : A)) l = 0 := by
  simpa using cutSum_zsmul 0 (fun _ _ => (0 : A)) l

open Raw Prism in
/-- The cut into pieces with `m + 1` and `r + 1` entries restricts the sequence to the consecutive
indices `0, …, m` and `m, …, m + r`. -/
theorem cutSum_ofFn (ψ : List V → List V → A) {n : ℕ} (g : Fin (n + 1) → V) :
    cutSum ψ (List.ofFn g) = splits n fun m r h =>
      ψ (List.ofFn fun k => g ((sliceMap 0 m (by omega)).toOrderHom k))
        (List.ofFn fun k => g ((sliceMap m r h.le).toOrderHom k)) := by
  have whole {n : ℕ} (g : Fin (n + 1) → V) :
      (List.ofFn fun k => g ((sliceMap 0 n (by omega)).toOrderHom k)) = List.ofFn g :=
    congrArg List.ofFn (funext fun k => congrArg g (Fin.ext (Nat.zero_add k.val)))
  have start {n : ℕ} (g : Fin (n + 1) → V) :
      (List.ofFn fun k => g ((sliceMap 0 0 (by omega)).toOrderHom k)) = [g 0] := by
    rw [List.ofFn_succ, List.ofFn_zero]
    rfl
  induction n generalizing ψ with
  | zero =>
    rw [splits_zero_degree, whole g, List.ofFn_succ, List.ofFn_zero, cutSum_cons, cutSum_nil,
      add_zero]
  | succ n ih =>
    rw [splits_succ_left, start, whole g, List.ofFn_succ, cutSum_cons, ih]
    congr 1
    refine splits_congr fun m r h => congrArg₂ ψ ?_ ?_
    · rw [List.ofFn_succ (n := m + 1)]
      rfl
    · exact congrArg List.ofFn (funext fun k => congrArg g (Fin.ext (Nat.succ_add m k.val).symm))

/-! ## The signed sum over the shuffles -/

/-- The signed sum of the values of `φ` on all shuffles of two sequences, by recursion on the
first step. A first step in the second direction passes all remaining steps in the first
direction, which gives its sign. The value is zero if one of the lists is empty. -/
def shuffleSum (φ : List (V × W) → A) : List V → List W → A
  | [], _ => 0
  | _ :: _, [] => 0
  | [v], [w] => φ [(v, w)]
  | v :: v' :: x, [w] => shuffleSum (fun l => φ ((v, w) :: l)) (v' :: x) [w]
  | [v], w :: w' :: y => shuffleSum (fun l => φ ((v, w) :: l)) [v] (w' :: y)
  | v :: v' :: x, w :: w' :: y =>
      shuffleSum (fun l => φ ((v, w) :: l)) (v' :: x) (w :: w' :: y) +
        (-1 : ℤ) ^ (x.length + 1) •
          shuffleSum (fun l => φ ((v, w) :: l)) (v :: v' :: x) (w' :: y)
termination_by x y => x.length + y.length

@[simp] theorem shuffleSum_nil_left (φ : List (V × W) → A) (y : List W) :
    shuffleSum φ [] y = 0 := by rw [shuffleSum]

@[simp] theorem shuffleSum_nil_right (φ : List (V × W) → A) (x : List V) :
    shuffleSum φ x [] = 0 := by cases x <;> rw [shuffleSum]

@[simp] theorem shuffleSum_singleton (φ : List (V × W) → A) (v : V) (w : W) :
    shuffleSum φ [v] [w] = φ [(v, w)] := by rw [shuffleSum]

/-- The recursion on the first step in a single formula. If one of the sequences has only one
entry, then one of the two summands vanishes. -/
theorem shuffleSum_cons (φ : List (V × W) → A) (v : V) (w : W) {x : List V} {y : List W}
    (h : x ≠ [] ∨ y ≠ []) :
    shuffleSum φ (v :: x) (w :: y) =
      shuffleSum (fun l => φ ((v, w) :: l)) x (w :: y) +
        (-1 : ℤ) ^ x.length • shuffleSum (fun l => φ ((v, w) :: l)) (v :: x) y := by
  match x, y with
  | [], [] => simp at h
  | [], w' :: y =>
    conv_lhs => rw [shuffleSum]
    simp
  | v' :: x, [] =>
    conv_lhs => rw [shuffleSum]
    simp
  | v' :: x, w' :: y =>
    conv_lhs => rw [shuffleSum]
    rfl

/-- Induction along the recursion of `shuffleSum`. -/
theorem shuffle_induction {motive : List V → List W → Prop}
    (nil_left : ∀ y, motive [] y) (nil_right : ∀ x, motive x [])
    (singleton : ∀ v w, motive [v] [w])
    (cons : ∀ v w x y, x ≠ [] ∨ y ≠ [] → motive x (w :: y) → motive (v :: x) y →
      motive (v :: x) (w :: y)) : ∀ x y, motive x y
  | [], y => nil_left y
  | v :: x, [] => nil_right (v :: x)
  | v :: x, w :: y => by
    by_cases h : x ≠ [] ∨ y ≠ []
    · exact cons v w x y h (shuffle_induction nil_left nil_right singleton cons x (w :: y))
        (shuffle_induction nil_left nil_right singleton cons (v :: x) y)
    · simp only [ne_eq, not_or, not_not] at h
      obtain ⟨rfl, rfl⟩ := h
      exact singleton v w
termination_by x y => x.length + y.length

/-- The sum only involves the values on sequences whose number of entries is one less than the
sum of the numbers of entries of `x` and `y`. -/
theorem shuffleSum_congr {φ ψ : List (V × W) → A} {x : List V} {y : List W}
    (h : ∀ l, l ≠ [] → l.length + 1 = x.length + y.length → φ l = ψ l) :
    shuffleSum φ x y = shuffleSum ψ x y := by
  induction x, y using shuffle_induction generalizing φ ψ with
  | nil_left y => simp
  | nil_right x => simp
  | singleton v w => simp [h]
  | cons v w x y hxy ih₁ ih₂ =>
    simp only [List.length_cons] at h ih₁ ih₂
    rw [shuffleSum_cons _ _ _ hxy, shuffleSum_cons _ _ _ hxy,
      ih₁ fun l _ hl => h _ (List.cons_ne_nil _ l) (by rw [List.length_cons]; omega),
      ih₂ fun l _ hl => h _ (List.cons_ne_nil _ l) (by rw [List.length_cons]; omega)]

theorem shuffleSum_add (φ ψ : List (V × W) → A) (x : List V) (y : List W) :
    shuffleSum (fun l => φ l + ψ l) x y = shuffleSum φ x y + shuffleSum ψ x y := by
  induction x, y using shuffle_induction generalizing φ ψ with
  | nil_left y => simp
  | nil_right x => simp
  | singleton v w => simp
  | cons v w x y hxy ih₁ ih₂ =>
    simp only [shuffleSum_cons _ _ _ hxy, ih₁, ih₂, smul_add]
    abel

theorem shuffleSum_zsmul (z : ℤ) (φ : List (V × W) → A) (x : List V) (y : List W) :
    shuffleSum (fun l => z • φ l) x y = z • shuffleSum φ x y := by
  induction x, y using shuffle_induction generalizing φ with
  | nil_left y => simp
  | nil_right x => simp
  | singleton v w => simp
  | cons v w x y hxy ih₁ ih₂ =>
    simp only [shuffleSum_cons _ _ _ hxy, ih₁, ih₂, smul_add, smul_comm z]

/-- An additive map can be applied to the values of `φ`. -/
theorem map_shuffleSum {B : Type*} [AddCommGroup B] (f : A →+ B) (φ : List (V × W) → A)
    (x : List V) (y : List W) :
    f (shuffleSum φ x y) = shuffleSum (fun l => f (φ l)) x y := by
  induction x, y using shuffle_induction generalizing φ with
  | nil_left y => simp
  | nil_right x => simp
  | singleton v w => simp
  | cons v w x y hxy ih₁ ih₂ =>
    rw [shuffleSum_cons _ _ _ hxy, shuffleSum_cons _ _ _ hxy, map_add, map_zsmul, ih₁, ih₂]

theorem shuffleSum_neg (φ : List (V × W) → A) (x : List V) (y : List W) :
    shuffleSum (fun l => -φ l) x y = -shuffleSum φ x y := by
  simpa using shuffleSum_zsmul (-1) φ x y

theorem shuffleSum_sub (φ ψ : List (V × W) → A) (x : List V) (y : List W) :
    shuffleSum (fun l => φ l - ψ l) x y = shuffleSum φ x y - shuffleSum ψ x y := by
  simp only [sub_eq_add_neg, shuffleSum_add, shuffleSum_neg]

/-- The iterated sum over the shuffles of two pairs of sequences is the product of the two sums
if the summand is a product. The coefficient `κ` may depend on the dimensions of the two
sequences of pairs, which are the same for all shuffles. -/
theorem shuffleSum_mul {R : Type*} [Ring R] (κ : ℕ → ℕ → ℤ) (φ ψ : List (V × W) → R)
    (x₁ x₂ : List V) (y₁ y₂ : List W) :
    shuffleSum (fun l₁ => shuffleSum (fun l₂ =>
        κ (l₁.length - 1) (l₂.length - 1) • (φ l₁ * ψ l₂)) x₂ y₂) x₁ y₁ =
      κ (x₁.length + y₁.length - 2) (x₂.length + y₂.length - 2) •
        (shuffleSum φ x₁ y₁ * shuffleSum ψ x₂ y₂) := by
  have second (l₁ : List (V × W)) (h₁ : l₁.length + 1 = x₁.length + y₁.length) :
      shuffleSum (fun l₂ => κ (l₁.length - 1) (l₂.length - 1) • (φ l₁ * ψ l₂)) x₂ y₂ =
        κ (x₁.length + y₁.length - 2) (x₂.length + y₂.length - 2) •
          (φ l₁ * shuffleSum ψ x₂ y₂) := by
    rw [← AddMonoidHom.coe_mulLeft, map_shuffleSum, ← shuffleSum_zsmul]
    refine shuffleSum_congr fun l₂ _ h₂ => ?_
    rw [show l₁.length - 1 = x₁.length + y₁.length - 2 by omega,
      show l₂.length - 1 = x₂.length + y₂.length - 2 by omega, AddMonoidHom.coe_mulLeft]
  rw [shuffleSum_congr fun l₁ _ h₁ => second l₁ h₁, shuffleSum_zsmul]
  exact congrArg _ (map_shuffleSum (AddMonoidHom.mulRight (shuffleSum ψ x₂ y₂)) φ x₁ y₁).symm

/-! ## The inner boundary of the shuffles -/

private theorem lowerFaces_left (φ : List (V × W) → A) (v : V) (w : W) (x : List V)
    (y : List W) :
    lowerFaces (fun x' => shuffleSum φ (v :: x') (w :: y)) x =
      lowerFaces (fun x' => shuffleSum (fun l => φ ((v, w) :: l)) x' (w :: y)) x +
        (-1 : ℤ) ^ (x.length - 1) •
          lowerFaces (fun x' => shuffleSum (fun l => φ ((v, w) :: l)) (v :: x') y) x := by
  rw [← lowerFaces_zsmul, ← lowerFaces_add]
  refine lowerFaces_congr fun x' hx hl => ?_
  rw [shuffleSum_cons _ _ _ (Or.inl hx), show x.length - 1 = x'.length by omega]

private theorem lowerFaces_right (φ : List (V × W) → A) (v : V) (w : W) (x : List V)
    (y : List W) :
    lowerFaces (fun y' => shuffleSum φ (v :: x) (w :: y')) y =
      lowerFaces (fun y' => shuffleSum (fun l => φ ((v, w) :: l)) x (w :: y')) y +
        (-1 : ℤ) ^ x.length •
          lowerFaces (fun y' => shuffleSum (fun l => φ ((v, w) :: l)) (v :: x) y') y := by
  rw [← lowerFaces_zsmul, ← lowerFaces_add]
  exact lowerFaces_congr fun y' hy _ => shuffleSum_cons _ _ _ (Or.inr hy)

/-- The boundary identity with all faces except the last one. After the first step of a path
the remaining path has the same form, so this identity follows by recursion on the first step.
The deletion of the second vertex of a path which starts with two different steps occurs twice,
with opposite signs. -/
theorem shuffleSum_lowerFaces (φ : List (V × W) → A) (x : List V) (y : List W) :
    shuffleSum (lowerFaces φ) x y =
      lowerFaces (fun x' => shuffleSum φ x' y) x +
        (-1 : ℤ) ^ (x.length - 1) • lowerFaces (fun y' => shuffleSum φ x y') y := by
  induction x, y using shuffle_induction generalizing φ with
  | nil_left y => simp
  | nil_right x => simp
  | singleton v w => simp
  | cons v w x y hxy ih₁ ih₂ =>
    have key : shuffleSum (lowerFaces φ) (v :: x) (w :: y) =
        shuffleSum (fun l => φ l - lowerFaces (fun l' => φ ((v, w) :: l')) l) x (w :: y) +
          (-1 : ℤ) ^ x.length •
            shuffleSum (fun l => φ l - lowerFaces (fun l' => φ ((v, w) :: l')) l) (v :: x) y := by
      rw [shuffleSum_cons _ _ _ hxy,
        shuffleSum_congr (x := x) fun l hl _ => lowerFaces_cons φ (v, w) hl,
        shuffleSum_congr (y := y) fun l hl _ => lowerFaces_cons φ (v, w) hl]
    rw [key, shuffleSum_sub, shuffleSum_sub, ih₁, ih₂,
      lowerFaces_cons_of_nil (φ := fun x' => shuffleSum φ x' (w :: y)) (by simp),
      lowerFaces_cons_of_nil (φ := fun x' => shuffleSum (fun l => φ ((v, w) :: l)) x' y) (by simp),
      lowerFaces_cons_of_nil (φ := fun y' => shuffleSum φ (v :: x) y') (by simp),
      lowerFaces_cons_of_nil (φ := fun y' => shuffleSum (fun l => φ ((v, w) :: l)) x y') (by simp),
      lowerFaces_left, lowerFaces_right]
    cases x with
    | nil => simp
    | cons v' x =>
      simp only [List.length_cons, Nat.add_sub_cancel, pow_succ, mul_neg_one, neg_smul, smul_add,
        smul_sub, smul_smul, smul_neg]
      abel

/-- The inner boundary is a derivation for the shuffle product. The inner faces of the shuffles
of `x` and `y` are the shuffles of the inner faces of `x` with `y` and, with the sign
`(-1) ^ q`, the shuffles of `x` with the inner faces of `y`, where `x` has `q + 1` entries. -/
theorem shuffleSum_innerFaces (φ : List (V × W) → A) (x : List V) (y : List W) :
    shuffleSum (innerFaces φ) x y =
      innerFaces (fun x' => shuffleSum φ x' y) x +
        (-1 : ℤ) ^ (x.length - 1) • innerFaces (fun y' => shuffleSum φ x y') y := by
  match x, y with
  | [], y => simp
  | v :: x, [] => simp
  | v :: x, w :: y =>
    by_cases hxy : x ≠ [] ∨ y ≠ []
    · rw [shuffleSum_cons _ _ _ hxy]
      simp only [innerFaces_cons, shuffleSum_neg]
      rw [shuffleSum_lowerFaces, shuffleSum_lowerFaces, lowerFaces_left, lowerFaces_right,
        lowerFaces_cons_of_nil (φ := fun x' => shuffleSum (fun l => φ ((v, w) :: l)) x' y)
          (by simp),
        lowerFaces_cons_of_nil (φ := fun y' => shuffleSum (fun l => φ ((v, w) :: l)) x y')
          (by simp)]
      cases x with
      | nil => simp
      | cons v' x =>
        simp only [List.length_cons, Nat.add_sub_cancel, pow_succ, mul_neg_one, neg_smul, smul_add,
          smul_sub, smul_smul, smul_neg]
        abel
    · simp only [ne_eq, not_or, not_not] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      simp [innerFaces_cons]

/-! ## The cuts of the shuffles -/

private theorem length_eq_succ {T : Type*} {l : List T} (hl : l ≠ []) :
    ∃ k, l.length = k + 1 :=
  ⟨l.length - 1, by have := List.length_pos_iff.mpr hl; omega⟩

/-- A shuffle of `x` and `y` with a cut is the same as a cut of `x`, a cut of `y` and shuffles
of the two first pieces and of the two second pieces. The base steps of the first piece pass
the parameter steps of the second piece, which gives the sign. -/
theorem shuffleSum_cutSum (ψ : List (V × W) → List (V × W) → A) (x : List V) (y : List W) :
    shuffleSum (cutSum ψ) x y =
      cutSum (fun x₁ x₂ => cutSum (fun y₁ y₂ =>
        (-1 : ℤ) ^ ((x₂.length - 1) * (y₁.length - 1)) •
          shuffleSum (fun l₁ => shuffleSum (ψ l₁) x₂ y₂) x₁ y₁) y) x := by
  induction x, y using shuffle_induction generalizing ψ with
  | nil_left y => simp
  | nil_right x => simp
  | singleton v w => simp [cutSum_cons]
  | cons v w x y hxy ih₁ ih₂ =>
    -- The cut at the first vertex is separated from the cuts after the first step.
    have left : shuffleSum (cutSum ψ) (v :: x) (w :: y) =
        shuffleSum (ψ [(v, w)]) (v :: x) (w :: y) +
          (shuffleSum (cutSum fun l₁ l₂ => ψ ((v, w) :: l₁) l₂) x (w :: y) +
            (-1 : ℤ) ^ x.length •
              shuffleSum (cutSum fun l₁ l₂ => ψ ((v, w) :: l₁) l₂) (v :: x) y) := by
      rw [shuffleSum_cons _ _ _ hxy, shuffleSum_cons (ψ [(v, w)]) _ _ hxy]
      simp only [cutSum_cons, shuffleSum_add, smul_add]
      abel
    rw [left, ih₁, ih₂]
    simp only [cutSum_cons, shuffleSum_singleton, List.length_cons, List.length_nil,
      Nat.add_sub_cancel, Nat.zero_add, Nat.sub_self, mul_zero, pow_zero, one_smul]
    rw [cutSum_add, cutSum_add, smul_add, ← cutSum_zsmul, ← cutSum_zsmul]
    have regroup {f a b c d a' c' e : A} (ha : a' = a) (hc : c' = c) (he : e = b + d) :
        f + (a + b + (c + d)) = f + c' + (a' + e) := by
      rw [ha, hc, he]
      abel
    refine regroup ?_ ?_ ?_
    · refine cutSum_congr fun x₁ x₂ hx _ _ => ?_
      rw [shuffleSum_cons _ _ _ (Or.inl hx), shuffleSum_nil_right, smul_zero, add_zero]
    · refine cutSum_congr fun y₁ y₂ hy _ _ => ?_
      obtain ⟨k, hk⟩ := length_eq_succ hy
      rw [shuffleSum_cons _ _ _ (Or.inr hy), shuffleSum_nil_left, zero_add, List.length_nil,
        pow_zero, one_smul, smul_smul, ← pow_add, hk, Nat.add_sub_cancel, Nat.mul_succ,
        Nat.add_comm]
    · rw [← cutSum_add]
      refine cutSum_congr fun x₁ x₂ hx₁ hx₂ hx => ?_
      rw [← cutSum_zsmul, ← cutSum_add]
      refine cutSum_congr fun y₁ y₂ hy _ _ => ?_
      obtain ⟨k, hk⟩ := length_eq_succ hy
      obtain ⟨b, hb⟩ := length_eq_succ hx₂
      rw [shuffleSum_cons _ _ _ (Or.inl hx₁), smul_add, smul_smul, smul_smul, ← pow_add,
        ← pow_add, show x.length = x₁.length + b by omega, hk, hb, Nat.add_sub_cancel,
        Nat.add_sub_cancel, show b * (k + 1) + x₁.length = x₁.length + b + b * k by ring]

/-! ## Comparison with the sum over the paths -/

section Paths

open ShufflePath

/-- The sequence of pairs which a word of steps reads off from two sequences. -/
def pathVertices : List Bool → List V → List W → List (V × W)
  | [], v :: _, w :: _ => [(v, w)]
  | true :: u, v :: x, w :: y => (v, w) :: pathVertices u x (w :: y)
  | false :: u, v :: x, w :: y => (v, w) :: pathVertices u (v :: x) y
  | _, _, _ => []

/-- The recursion on the first step lists all words with the signs of their inversions. -/
theorem shuffleSum_eq_words (φ : List (V × W) → A) (v : V) (w : W) (x : List V) (y : List W) :
    shuffleSum φ (v :: x) (w :: y) = ∑ u ∈ words x.length y.length,
      (-1 : ℤ) ^ inversions u • φ (pathVertices u (v :: x) (w :: y)) := by
  induction x generalizing φ v y w with
  | nil =>
    induction y generalizing φ w with
    | nil => simp [sum_words_zero_zero, inversions_nil, pathVertices]
    | cons w' y ih =>
      rw [shuffleSum_cons _ _ _ (Or.inr (List.cons_ne_nil w' y)), shuffleSum_nil_left, ih]
      simp only [List.length_nil, List.length_cons, sum_words_zero_succ, zero_add, pow_zero,
        one_smul]
      refine sum_congr rfl fun u hu => ?_
      rw [inversions_false, (mem_words.mp hu).1, zero_add]
      rfl
  | cons v' x ihx =>
    induction y generalizing φ w with
    | nil =>
      rw [shuffleSum_cons _ _ _ (Or.inl (List.cons_ne_nil v' x)), shuffleSum_nil_right, ihx]
      simp only [List.length_nil, List.length_cons, sum_words_succ_zero, smul_zero, add_zero,
        inversions_true]
      rfl
    | cons w' y ihy =>
      rw [shuffleSum_cons _ _ _ (Or.inr (List.cons_ne_nil w' y)), ihx, ihy]
      simp only [List.length_cons, sum_words_succ_succ, inversions_true, smul_sum, smul_smul]
      congr 1
      refine sum_congr rfl fun u hu => ?_
      rw [inversions_false, (mem_words.mp hu).1, ← pow_add]
      rfl

/-- The pair with index `k` along a path consists of the entries whose indices are the
coordinates of the vertex `k`. -/
theorem pathVertices_ofFn (u : List Bool) {q p : ℕ} (hq : u.count true = q)
    (hp : u.count false = p) (x : Fin (q + 1) → V) (y : Fin (p + 1) → W) :
    pathVertices u (List.ofFn x) (List.ofFn y) =
      List.ofFn fun k : Fin (p + q + 1) =>
        (x ((ShufflePath.mk u hq hp).param.toOrderHom k),
          y ((ShufflePath.mk u hq hp).base.toOrderHom k)) := by
  induction u generalizing q p with
  | nil =>
    subst hq hp
    simp only [List.ofFn_succ, pathVertices]
    rfl
  | cons b u ih =>
    cases b with
    | true =>
      obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨u.count true, by rw [← hq, List.count_cons_self]⟩
      have hq' : u.count true = q := by simpa using hq
      have hp' : u.count false = p := by simpa using hp
      rw [List.ofFn_succ (f := x), List.ofFn_succ (f := y), pathVertices, ← List.ofFn_succ (f := y),
        ih hq' hp']
      conv_rhs => rw [List.ofFn_succ]
      congr 2
      funext k
      refine Prod.ext (congrArg x (Fin.ext ?_)) (congrArg y (Fin.ext ?_))
      · change (u.take k.val).count true + 1 = ((true :: u).take (k.val + 1)).count true
        rw [List.take_succ_cons, List.count_cons_self]
      · change (u.take k.val).count false = ((true :: u).take (k.val + 1)).count false
        rw [List.take_succ_cons, List.count_cons_of_ne (by simp)]
    | false =>
      obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨u.count false, by rw [← hp, List.count_cons_self]⟩
      have hq' : u.count true = q := by simpa using hq
      have hp' : u.count false = p := by simpa using hp
      rw [List.ofFn_succ (f := x), List.ofFn_succ (f := y), pathVertices, ← List.ofFn_succ (f := x),
        ih hq' hp']
      conv_rhs => rw [List.ofFn_succ, List.ofFn_congr (show p + 1 + q = p + q + 1 by omega)]
      congr 2
      funext k
      refine Prod.ext (congrArg x (Fin.ext ?_)) (congrArg y (Fin.ext ?_))
      · change (u.take k.val).count true = ((false :: u).take (k.val + 1)).count true
        rw [List.take_succ_cons, List.count_cons_of_ne (by simp)]
      · change (u.take k.val).count false + 1 = ((false :: u).take (k.val + 1)).count false
        rw [List.take_succ_cons, List.count_cons_self]

/-- The signed sum over the shuffles of two sequences as a sum over the shuffle paths. The
vertices of the path `γ` select the pairs, and its inversions give the sign. -/
theorem shuffleSum_ofFn (φ : List (V × W) → A) {q p : ℕ} (x : Fin (q + 1) → V)
    (y : Fin (p + 1) → W) :
    shuffleSum φ (List.ofFn x) (List.ofFn y) =
      ∑ γ : ShufflePath q p, (-1 : ℤ) ^ γ.inv • φ (List.ofFn fun k : Fin (p + q + 1) =>
        (x (γ.param.toOrderHom k), y (γ.base.toOrderHom k))) := by
  have h := shuffleSum_eq_words φ (x 0) (y 0) (List.ofFn fun i : Fin q => x i.succ)
    (List.ofFn fun i : Fin p => y i.succ)
  rw [← List.ofFn_succ (f := x), ← List.ofFn_succ (f := y), List.length_ofFn, List.length_ofFn,
    ← sum_word] at h
  rw [h]
  refine Fintype.sum_congr _ _ fun γ => ?_
  rw [pathVertices_ofFn γ.word γ.count_true γ.count_false]
  rfl

end Paths

end GlobalResolutions.Shuffle
