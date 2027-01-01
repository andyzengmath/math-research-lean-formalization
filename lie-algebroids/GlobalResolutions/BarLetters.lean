module

public import GlobalResolutions.HigherCoherence
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# The bar differential of a dg category

The structure `HigherCoherence.Bar` contains the degrees of the letters and the bar differential of
words, and the theorem on the closedness of the inverse of an edge assumes the coderivation identity
`HigherCoherence.Bar.Coderivation`. This file constructs the bar differential from the operations of
a dg category and proves this identity.

The letters are the homogeneous morphisms. They have a degree and a differential, and two letters
have a product if they are composable. On the suspended letters the bar differential has the
components `s x ↦ -s (d x)` and `s x ⊗ s y ↦ (-1)^|x| s (x y)`.

* `HigherCoherence.Letters` contains the operations on the letters. The relations of a dg category
  are not needed for the coderivation identity and are not assumed.
* `HigherCoherence.Letters.bar` is the source with this bar differential.
* `HigherCoherence.Letters.pre_cons` is the recursion for the composite of a collection with the bar
  differential.
* `HigherCoherence.Letters.coderivation` is the coderivation identity.
-/

namespace GlobalResolutions.HigherCoherence

open Raw

/-- The operations of a dg category on its homogeneous morphisms. The product `mul x y` is the
composite of `x` and `y`, where `y` is applied first, and it is `none` if the two morphisms are not
composable. -/
structure Letters (L : Type*) where
  /-- The degree of a morphism. -/
  degree : L → ℤ
  /-- The differential of a morphism. -/
  d : L → L
  /-- The composite of two morphisms, if they are composable. -/
  mul : L → L → Option L

namespace Letters

variable {L : Type*} (T : Letters L)

/-- The term of the bar differential of a word with the first letter `x` in which `x` is multiplied
with the second letter. It is absent if the two letters are not composable. -/
def merge (x : L) : List L → List (ℤ × List L)
  | [] => []
  | y :: w => match T.mul x y with
    | none => []
    | some z => [(koszul (T.degree x), z :: w)]

/-- The bar differential of a word. The terms are the differentials of the letters and the products
of two consecutive letters, with the signs for passing the suspended letters on the left. -/
def differential : List L → List (ℤ × List L)
  | [] => []
  | x :: w => (-1, T.d x :: w) :: (T.merge x w ++
      (differential w).map fun z => (koszul (T.degree x - 1) * z.1, x :: z.2))

/-- The words of suspended letters with the bar differential. -/
def bar : Bar L := ⟨T.degree, T.differential⟩

@[simp] theorem bar_degree (x : L) : T.bar.degree x = T.degree x := rfl

variable {A : Type*} [Ring A]

/-- The value of a collection on the terms in which the first letter is multiplied with the second
letter. -/
private def mergeTerm (u : List L → A) (x : L) (w : List L) : A :=
  ((T.merge x w).map fun z => z.1 • u z.2).sum

@[simp] theorem pre_nil (u : List L → A) : T.bar.pre u [] = 0 := rfl

private theorem pre_cons' (u : List L → A) (x : L) (w : List L) :
    T.bar.pre u (x :: w) = -u (T.d x :: w) + (T.mergeTerm u x w +
      koszul (T.degree x - 1) • T.bar.pre (fun v => u (x :: v)) w) := by
  simp only [Bar.pre, bar, differential, List.map_cons, List.sum_cons, List.map_append,
    List.sum_append, List.map_map, neg_smul, one_smul, mergeTerm, Function.comp_def]
  congr 2
  rw [List.smul_sum, List.map_map]
  simp only [Function.comp_def, smul_smul]

/-- The composite of a collection `u` with the bar differential on a word with first letter `x`. -/
theorem pre_cons (u : List L → A) (x : L) (w : List L) :
    T.bar.pre u (x :: w) = -u (T.d x :: w) +
      (((T.merge x w).map fun z => z.1 • u z.2).sum +
        koszul (T.degree x - 1) • T.bar.pre (fun v => u (x :: v)) w) :=
  T.pre_cons' u x w

/-- The sum of a function of two words over all decompositions of a word. -/
private def delta (G : List L → List L → A) (t : List L) : A :=
  splits t.length fun i _ _ => G (t.take i) (t.drop i)

private theorem delta_cons (G : List L → List L → A) (x : L) (w : List L) :
    delta G (x :: w) = G [] (x :: w) + delta (fun l r => G (x :: l) r) w := by
  simp only [delta, List.length_cons, splits_succ_left]
  rfl

private theorem pre_add (u v : List L → A) (w : List L) :
    T.bar.pre (fun t => u t + v t) w = T.bar.pre u w + T.bar.pre v w := by
  simp only [Bar.pre, smul_add]
  exact List.sum_map_add

/-- The multiplication of the first two letters commutes with the decompositions of a word. -/
private theorem mergeTerm_delta (G : List L → List L → A) (x : L) (w : List L) :
    T.mergeTerm (delta G) x w = T.mergeTerm (G []) x w +
      splits w.length fun i _ _ => T.mergeTerm (fun l => G l (w.drop i)) x (w.take i) := by
  cases w with
  | nil => simp [mergeTerm, merge]
  | cons y w =>
    simp only [List.length_cons, splits_succ_left]
    unfold mergeTerm merge
    cases h : T.mul x y with
    | none => simp [h]
    | some z =>
      simp only [h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, delta_cons,
        smul_add, List.take_zero, List.take_succ_cons, List.drop_succ_cons, zero_add]
      congr 1
      rw [delta, smul_splits]

/-- **The bar differential is a coderivation.** This is the assumption on the source in
`HigherNaturality.edge_inverse_closed`. -/
theorem coderivation (A : Type*) [Ring A] : T.bar.Coderivation A := by
  intro G w
  change T.bar.pre (delta G) w = _
  induction w generalizing G with
  | nil => simp
  | cons x w ih =>
    have e : (fun v => delta G (x :: v)) =
        fun v => G [] (x :: v) + delta (fun l r => G (x :: l) r) v :=
      funext fun v => delta_cons G x v
    rw [pre_cons', delta_cons, mergeTerm_delta, e, pre_add, ih, List.length_cons, splits_succ_left]
    simp only [List.take_zero, List.drop_zero, pre_nil, zero_add, Bar.wordDegree, List.map_nil,
      List.sum_nil, koszul_zero, one_smul, List.take_succ_cons, List.drop_succ_cons, pre_cons',
      List.map_cons, List.sum_cons, smul_add, smul_splits, smul_smul]
    simp only [splits_add, koszul_add, one_mul]
    have neg : splits w.length (fun i _ _ => -G (T.d x :: w.take i) (w.drop i)) =
        -delta (fun l r => G (T.d x :: l) r) w := by
      rw [delta, ← neg_one_smul ℤ (splits w.length _), smul_splits]
      simp
    rw [neg]
    rw [bar_degree]
    abel

end Letters

end GlobalResolutions.HigherCoherence
