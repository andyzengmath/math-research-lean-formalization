module

public import GlobalResolutions.Convolution
public import GlobalResolutions.TwistedPrism
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Higher coefficient naturality

This file contains the algebraic part of the proof of Theorem 9.9. The identities of Lemma 9.8 are
the fields of the structure `Prisms`. The shuffle operators on simplicial cochains satisfy them, see
`Raw.higherPrisms` in `GlobalResolutions.HigherPrism`. The results of this file are applied to these
operators in `GlobalResolutions.HigherNaturality`.

* `Bar` describes the words of suspended homogeneous morphisms of a source category and their bar
  differential. A word is a list, and its first letter is the morphism which is applied last.
* `Bar.star` is the convolution product of collections on words, and `Bar.D` is the twisted
  differential of a transformation between two functors.
* `Bar.Family` is a functor with values in a cochain ring. Its values form a collection of degree
  one which satisfies the Maurer–Cartan equation.
* `Prisms.coherence` is the coherence equation for the transformations `Prisms.T` of all parameter
  simplices of positive dimension, on words of arbitrary length.
* `Bar.inverse` constructs the inverse of a collection of degree zero from the inverse of its value
  on the empty word. By `Bar.inverse_closed` the inverse of a closed collection is closed, if the
  bar differential satisfies the coderivation identity `Bar.Coderivation`.

All values lie in one common ring. For a source with several objects this is a ring of block
matrices, and the value on a word of morphisms which are not composable is zero. It is not assumed
that the square of the bar differential is zero.
-/

open CategoryTheory
open scoped Simplicial

namespace GlobalResolutions.HigherCoherence

open Raw TwistedPrism
open GlobalResolutions.Prism

variable {L A B : Type*} [Ring A] [Ring B]

/-! ## Signs and the two kinds of cut -/

private theorem even_shift (i j : ℤ) : koszul (i + 2 * j) = koszul i := by
  rw [two_mul, koszul_add, koszul_add, koszul_sq, mul_one]

/-- The sign identity for the product rule on words. Here `m` and `n` are the degrees of the two
collections, `a` and `b` are the lengths of the two parts of the parameter simplex, and `t` is the
degree of the left subword. The two exponents differ by `2 * b * t`. -/
theorem bar_cut_sign (m n t : ℤ) (a b : ℕ) :
    koszul (n * t) * koszul (b * (m + t - a)) =
      koszul (b * (m - a)) * koszul ((n - b) * t) := by
  rw [← koszul_add, ← koszul_add,
    show n * t + b * (m + t - a) = b * (m - a) + (n - b) * t + 2 * (b * t) by ring,
    even_shift]

/-- The sign of the cut `a + b = q` in the coherence equation. -/
theorem mc_cut_sign {a b q : ℕ} (h : a + b = q) :
    koszul q * koszul (b * (1 - (a : ℤ))) = koszul (a * ((b : ℤ) - 1)) := by
  rw [← koszul_add, ← h, Nat.cast_add,
    show (a : ℤ) + b + b * (1 - (a : ℤ)) = -(a * ((b : ℤ) - 1)) + 2 * b by ring,
    even_shift, koszul_neg]

private theorem swap_splits {i j : ℕ}
    (F : ∀ a b : ℕ, a + b = i → ∀ p r : ℕ, p + r = j → A) :
    splits i (fun a b h => splits j (F a b h)) =
      splits j (fun p r h => splits i (fun a b e => F a b e p r h)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [splits_succ_left (n := i), splits_add]
    rw [ih (fun a b h => F (a + 1) b (by omega))]

/-- The sum of `F` over the cuts `a + b = q + 1` of a simplex of dimension `q + 1` into two parts of
positive length. -/
def innerCuts : (q : ℕ) → (∀ a b : ℕ, a + b = q + 1 → A) → A
  | 0, _ => 0
  | q + 1, F => splits q fun a b h => F (a + 1) (b + 1) (by omega)

/-- A sum over all cuts consists of the terms of the two extreme cuts and of the sum over the cuts
into two parts of positive length. -/
theorem splits_ends (q : ℕ) (F : ∀ a b : ℕ, a + b = q + 1 → A) :
    splits (q + 1) F = F 0 (q + 1) (by omega) + innerCuts q F + F (q + 1) 0 rfl := by
  cases q with
  | zero => simp [splits_succ_left, innerCuts]
  | succ q =>
    rw [splits_succ_left, splits_succ_right, ← add_assoc]
    rfl

/-! ## Suspended bar words -/

/-- The part of the bar construction of a small dg category which is used here. The letters are the
homogeneous morphisms, and the word `[x₁, …, x_k]` stands for `s x₁ ⊗ ⋯ ⊗ s x_k`. The morphism
`x_k` is applied first. Words of letters which are not composable are allowed. The bar differential
of a word is a finite signed sum of words. It is not assumed to have degree one or square zero,
since this is not used. The coderivation identity is the separate assumption `Bar.Coderivation`. -/
structure Bar (L : Type*) where
  /-- The degree of a letter before suspension. -/
  degree : L → ℤ
  /-- The bar differential of a word, as a list of words with integral coefficients. -/
  boundary : List L → List (ℤ × List L)

namespace Bar

variable (S : Bar L)

/-- The degree of a word of suspended letters. A letter `x` contributes `S.degree x - 1`. -/
def wordDegree (w : List L) : ℤ := (w.map fun x => S.degree x - 1).sum

theorem wordDegree_eq (w : List L) :
    S.wordDegree w = (w.map S.degree).sum - (w.length : ℤ) := by
  induction w with
  | nil => simp [wordDegree]
  | cons x w ih =>
    simp only [wordDegree, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ] at *
    omega

theorem wordDegree_append (l r : List L) :
    S.wordDegree (l ++ r) = S.wordDegree l + S.wordDegree r := by
  simp [wordDegree]

/-- A collection of degree `m` on suspended words. -/
def Homogeneous (C : Cochains A) (m : ℤ) (u : List L → A) : Prop :=
  ∀ w, u w ∈ C.grade (m + S.wordDegree w)

/-- The convolution product `u ⋆ v` of two collections, where `v` has degree `n`. Its value on a
word is the sum of `(-1)^(n |l|) u l * v r` over all decompositions of the word into a left part `l`
and a right part `r`, including the two decompositions with an empty part. -/
def star (n : ℤ) (u v : List L → A) (w : List L) : A :=
  splits w.length fun i _ _ =>
    koszul (n * S.wordDegree (w.take i)) • (u (w.take i) * v (w.drop i))

/-- The composite of a collection with the bar differential of the source. -/
def pre (u : List L → A) (w : List L) : A :=
  ((S.boundary w).map fun z => z.1 • u z.2).sum

theorem map_pre (P : A →+ B) (u : List L → A) (w : List L) :
    P (S.pre u w) = S.pre (fun v => P (u v)) w := by
  simp only [pre, map_list_sum, List.map_map, Function.comp_def, map_zsmul]

/-- The convolution differential `δ u - (-1)^m u ∘ b` of a collection `u` of degree `m`, where `b`
is the bar differential of the source. -/
def diff (C : Cochains A) (m : ℤ) (u : List L → A) (w : List L) : A :=
  C.δ (u w) - koszul m • S.pre u w

/-- The twisted differential `d u + left ⋆ u - (-1)^m u ⋆ right` of a collection `u` of degree `m`,
where `d` is the convolution differential. The collection `u` is a transformation from the functor
`right` to the functor `left`. For the transformation of a parameter simplex these are the functors
at the last and at the first vertex. -/
def D (C : Cochains A) (left right : List L → A) (m : ℤ) (u : List L → A) (w : List L) : A :=
  S.diff C m u w + S.star m left u w - koszul m • S.star 1 u right w

/-- A functor from the source to the cochain ring `C`. It is a collection `f` of degree one on the
suspended words which satisfies the Maurer–Cartan equation `d f + f ⋆ f = 0`. The value on the empty
word is the structure cochain of the objects, and the values on words of positive length are the
suspended Taylor components. The values need not be additive in the letters. -/
structure Family (C : Cochains A) where
  /-- The values on the words. -/
  f : List L → A
  /-- The collection has degree one. -/
  degree : S.Homogeneous C 1 f
  /-- The Maurer–Cartan equation, which contains the functor equations of all arities. -/
  mc : ∀ w, S.diff C 1 f w + S.star 1 f f w = 0

end Bar

/-! ## The unnormalized higher prism identities -/

variable {X : SSet} {C : Cochains A} {E : Cochains B} {q : ℕ}

/-- The face of `τ` on the vertices `0, …, a`. -/
def front (τ : X _⦋q⦌) {a b : ℕ} (h : a + b = q) : X _⦋a⦌ :=
  slice 0 a (by omega) τ

/-- The face of `τ` on the vertices `a, …, q`. It has the vertex `a` in common with `front`. -/
def back (τ : X _⦋q⦌) {a b : ℕ} (h : a + b = q) : X _⦋b⦌ :=
  slice a b h.le τ

/-- The first vertex of `τ`. -/
def first (τ : X _⦋q⦌) : X _⦋0⦌ := slice 0 0 (by omega) τ

/-- The last vertex of `τ`. -/
def last (τ : X _⦋q⦌) : X _⦋0⦌ := slice q 0 (by omega) τ

/-- Operators `P τ` from the cochain ring `C` to the cochain ring `E` for all simplices `τ` of a
simplicial set `X` of parameters, with the identities of Lemma 9.8. In the paper `X` is a standard
simplex. For a simplex `τ` of dimension `Q = q + 1` the field `differential` is the identity
`δ (P_τ x) - (-1)^Q P_τ (δ x) = (-1)^(Q + 1) ∑ (-1)^i P_{d_i τ} x`, where the sum runs over
`0 < i < Q`. The field `product` is the identity
`P_τ (x y) = ∑ (-1)^(b (m - a)) P_{τ[0,…,a]} x ⋅ P_{τ[a,…,q]} y`, where the sum runs over
`a + b = q` and `m` is the degree of `x`. The shuffle operators on cochains satisfy these
identities, see `Raw.higherPrisms`. -/
structure Prisms (X : SSet) (C : Cochains A) (E : Cochains B) where
  /-- The operator of a simplex. -/
  P : ∀ {q : ℕ}, X _⦋q⦌ → A →+ B
  /-- The operator of a `q`-simplex lowers the degree by `q`. -/
  shift : ∀ {q : ℕ} (τ : X _⦋q⦌) {m : ℤ} {x : A}, x ∈ C.grade m →
    P τ x ∈ E.grade (m - q)
  /-- The operator of a vertex commutes with the differentials. -/
  vertex : ∀ (v : X _⦋0⦌) {m : ℤ} {x : A}, x ∈ C.grade m → E.δ (P v x) = P v (C.δ x)
  /-- The boundary identity. Only the inner faces of the simplex occur. -/
  differential : ∀ {q : ℕ} (τ : X _⦋q + 1⦌) {m : ℤ} {x : A}, x ∈ C.grade m →
    E.δ (P τ x) - koszul (q + 1 : ℕ) • P τ (C.δ x) =
      koszul ((q : ℤ) + 1 + 1) • inner (fun i : Fin q => P (X.δ i.castSucc.succ τ) x)
  /-- The product rule. The two faces of the simplex have the vertex of the cut in common. -/
  product : ∀ {q : ℕ} (τ : X _⦋q⦌) {m n : ℤ} {x y : A}, x ∈ C.grade m → y ∈ C.grade n →
    P τ (x * y) = splits q fun a b h =>
      koszul (b * (m - a)) • (P (front τ h) x * P (back τ h) y)

namespace Prisms

variable (H : Prisms X C E) {S : Bar L} {m n : ℤ} {u v : List L → A}

/-- The collection which is obtained from `u` by applying the operator of the simplex `τ` to each
value. -/
def post (τ : X _⦋q⦌) (u : List L → A) (w : List L) : B := H.P τ (u w)

theorem post_degree (τ : X _⦋q⦌) (hu : S.Homogeneous C m u) :
    S.Homogeneous E (m - q) (H.post τ u) := by
  intro w
  rw [show m - q + S.wordDegree w = m + S.wordDegree w - q by omega]
  exact H.shift τ (hu w)

theorem post_pre (τ : X _⦋q⦌) (u : List L → A) (w : List L) :
    H.P τ (S.pre u w) = S.pre (H.post τ u) w :=
  S.map_pre (H.P τ) u w

/-- The boundary identity for the convolution differentials. The terms with the bar differential of
the source cancel. -/
theorem post_diff (τ : X _⦋q + 1⦌) (hu : S.Homogeneous C m u) (w : List L) :
    S.diff E (m - (q + 1 : ℕ)) (H.post τ u) w -
      koszul (q + 1 : ℕ) • H.P τ (S.diff C m u w) =
    koszul ((q : ℤ) + 1 + 1) • inner (fun i : Fin q => H.post (X.δ i.castSucc.succ τ) u w) := by
  calc
    _ = E.δ (H.P τ (u w)) - koszul (q + 1 : ℕ) • H.P τ (C.δ (u w)) := by
      simp only [Bar.diff, post, map_sub, map_zsmul, H.post_pre, smul_sub, smul_smul,
        koszul_sub, mul_comm (koszul m)]
      abel
    _ = _ := H.differential τ (hu w)

/-- The product rule for the convolution product. The operator of a parameter simplex applied to
`u ⋆ v` is a signed sum over the cuts of this simplex. The term of a cut is the product of the two
collections which are obtained from `u` and `v` by the operators of the two faces. -/
theorem post_star (τ : X _⦋q⦌) (hu : S.Homogeneous C m u) (hv : S.Homogeneous C n v)
    (w : List L) :
    H.P τ (S.star n u v w) = splits q fun a b h =>
      koszul (b * (m - a)) • S.star (n - b) (H.post (front τ h) u) (H.post (back τ h) v) w := by
  have cut (l r : List L) :
      H.P τ (koszul (n * S.wordDegree l) • (u l * v r)) = splits q fun a b h =>
        koszul (b * (m - a)) • (koszul ((n - b) * S.wordDegree l) •
          (H.P (front τ h) (u l) * H.P (back τ h) (v r))) := by
    rw [map_zsmul, H.product τ (hu l) (hv r), smul_splits]
    apply splits_congr
    intro a b _
    rw [smul_smul, smul_smul, bar_cut_sign]
  unfold Bar.star
  rw [map_splits]
  simp_rw [cut]
  rw [swap_splits]
  apply splits_congr
  intro a b h
  rw [smul_splits]
  rfl

variable (F : S.Family C)

/-- The transformation of a parameter simplex `τ` for the functor `F`. Its value on a word is the
operator of `τ` applied to the value of `F`. This includes the empty word. -/
def T (τ : X _⦋q⦌) : List L → B := H.post τ F.f

theorem degree (τ : X _⦋q⦌) : S.Homogeneous E (1 - q) (H.T F τ) :=
  H.post_degree τ F.degree

/-- The ordinary Taylor component on a word of length `k` has degree `1-q-k`. -/
theorem component_degree (τ : X _⦋q⦌) (w : List L) :
    H.T F τ w ∈ E.grade (1 - q - w.length + (w.map S.degree).sum) := by
  have h := H.degree F τ w
  rw [S.wordDegree_eq, show 1 - (q : ℤ) + ((w.map S.degree).sum - w.length) =
    1 - q - w.length + (w.map S.degree).sum by omega] at h
  exact h

/-- The functor at a vertex of the parameters. -/
def vertexFamily (x : X _⦋0⦌) : S.Family E where
  f := H.T F x
  degree := by simpa only [Nat.cast_zero, sub_zero] using H.degree F x
  mc w := by
    have h := congrArg (H.P x) (F.mc w)
    rw [map_add, map_zero, H.post_star x F.degree F.degree, splits_zero_degree] at h
    rw [Bar.diff, map_sub, map_zsmul, H.post_pre, ← H.vertex x (F.degree w)] at h
    simp only [front, back, slice_full, Nat.cast_zero, zero_mul,
      koszul_zero, one_smul, sub_zero] at h
    exact h

/-- The term of the cut `a + b = q` in the coherence equation. It is the convolution product of the
transformations of the faces of `τ` on the vertices `0, …, a` and `a, …, q`, with the sign
`(-1)^(a(b-1))`. -/
def cut (τ : X _⦋q⦌) (w : List L) (a b : ℕ) (h : a + b = q) : B :=
  koszul (a * ((b : ℤ) - 1)) •
    S.star (1 - b) (H.T F (front τ h)) (H.T F (back τ h)) w

theorem weighted_star (τ : X _⦋q⦌) (w : List L) :
    koszul q • H.P τ (S.star 1 F.f F.f w) = splits q (H.cut F τ w) := by
  rw [H.post_star τ F.degree F.degree, smul_splits]
  apply splits_congr
  intro a b h
  rw [smul_smul, mc_cut_sign h]
  rfl

/-- The operator of `τ` applied to the product in the Maurer–Cartan equation. The two extreme cuts
give the products with the functors at the first and at the last vertex. -/
theorem weighted_ends (τ : X _⦋q + 1⦌) (w : List L) :
    koszul (q + 1 : ℕ) • H.P τ (S.star 1 F.f F.f w) =
      S.star (1 - (q + 1 : ℕ)) (H.T F (first τ)) (H.T F τ) w +
        innerCuts q (H.cut F τ w) -
        koszul (1 - (q + 1 : ℕ)) • S.star 1 (H.T F τ) (H.T F (last τ)) w := by
  rw [H.weighted_star F τ w, splits_ends]
  simp only [cut, front, back, first, last, slice_full, Nat.cast_zero, zero_mul,
    koszul_zero, one_smul, sub_zero, zero_sub, mul_neg_one, koszul_neg, koszul_sub,
    koszul_one, neg_one_mul, neg_smul, sub_neg_eq_add]

/-- The sum of the transformations of the inner faces of a simplex of dimension `q + 1`. The index
`i : Fin q` belongs to the face without the vertex `i + 1`, which has the sign `(-1)^(i+1+q+1)`. -/
def faces (τ : X _⦋q + 1⦌) (w : List L) : B :=
  ∑ i : Fin q, koszul ((i.val : ℤ) + 1 + (q + 1 : ℕ)) •
    H.T F (X.δ i.castSucc.succ τ) w

private theorem face_sign (q i : ℕ) :
    koszul ((q : ℤ) + 1 + 1) * (-1 : ℤ) ^ (i + 1) =
      -koszul ((i : ℤ) + 1 + (q + 1 : ℕ)) := by
  rw [← koszul_natCast, Nat.cast_succ, Nat.cast_succ, koszul_add_one ((q : ℤ) + 1),
    neg_mul, ← koszul_add, add_comm ((q : ℤ) + 1)]

theorem inner_signed (τ : X _⦋q + 1⦌) (w : List L) :
    koszul ((q : ℤ) + 1 + 1) •
      inner (fun i : Fin q => H.post (X.δ i.castSucc.succ τ) F.f w) = -H.faces F τ w := by
  unfold faces inner
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, face_sign, neg_smul]
  rfl

/-- **Higher coefficient naturality.** The coherence equation for the transformation of a parameter
simplex `τ` of dimension `q + 1`, on words of arbitrary length. The first term is the twisted
differential for the functors at the first and at the last vertex of `τ`. The second term is the sum
over the cuts of `τ` into two faces of positive dimension, and the third term is the sum over the
inner faces of `τ`. -/
theorem coherence (τ : X _⦋q + 1⦌) (w : List L) :
    S.D E (H.T F (first τ)) (H.T F (last τ)) (1 - (q + 1 : ℕ)) (H.T F τ) w +
      innerCuts q (H.cut F τ w) + H.faces F τ w = 0 := by
  have h := H.post_diff τ F.degree w
  rw [eq_neg_of_add_eq_zero_left (F.mc w), map_neg, smul_neg, sub_neg_eq_add,
    H.weighted_ends F τ w, H.inner_signed F τ w] at h
  rw [Bar.D, add_eq_zero_iff_eq_neg, ← h]
  unfold T
  abel

/-- The transformation of an edge is closed. -/
theorem edge_closed (τ : X _⦋1⦌) :
    S.D E (H.T F (first τ)) (H.T F (last τ)) 0 (H.T F τ) = 0 := by
  funext w
  simpa [innerCuts, faces] using H.coherence F τ w

/-- The twisted differential of the transformation of a triangle is the transformation of its long
edge minus the product of the transformations of its two short edges. -/
theorem triangle (τ : X _⦋2⦌) (w : List L) :
    S.D E (H.T F (first τ)) (H.T F (last τ)) (-1) (H.T F τ) w =
      H.T F (X.δ 1 τ) w -
      S.star 0 (H.T F (slice 0 1 (by omega) τ)) (H.T F (slice 1 1 (by omega) τ)) w := by
  have h := H.coherence F τ w
  norm_num [innerCuts, cut, front, back, faces, Fin.sum_univ_one, koszul] at h
  rw [eq_sub_iff_add_eq]
  rw [← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

end Prisms

/-! ## The complete bar-length filtration -/

namespace Bar

variable (S : Bar L)

/-- The collection with the value `a` on the empty word and zero on all other words. For `a = 1`
this is the unit of the convolution product. -/
def atZero (a : A) (w : List L) : A := if w.length = 0 then a else 0

@[simp] theorem star_nil (n : ℤ) (u v : List L → A) : S.star n u v [] = u [] * v [] := by
  simp [star, wordDegree]

theorem atZero_star (n : ℤ) (a : A) (u : List L → A) (w : List L) :
    S.star n (atZero a) u w = a * u w := by
  cases w with
  | nil => simp [atZero]
  | cons x w =>
    rw [star, List.length_cons, splits_succ_left]
    simp [atZero, wordDegree]

theorem star_atZero (u : List L → A) (a : A) (w : List L) :
    S.star 0 u (atZero a) w = u w * a := by
  cases w with
  | nil => simp [atZero]
  | cons x w =>
    rw [star, List.length_cons, splits_succ_right]
    have h (i j : ℕ) (hij : i + j = w.length) : atZero a ((x :: w).drop i) = 0 := by
      simp only [atZero, List.length_drop, List.length_cons]
      exact ite_eq_right (by omega)
    rw [splits_eq_zero _ (fun i j hij => by rw [h i j hij, mul_zero, smul_zero]), zero_add]
    have ht : (x :: w).take (w.length + 1) = x :: w :=
      List.take_length (l := x :: w)
    have hd : (x :: w).drop (w.length + 1) = [] := List.drop_length (l := x :: w)
    rw [ht, hd]
    simp [atZero]

theorem atZero_mul (a b : A) :
    S.star 0 (atZero a) (atZero b) = atZero (a * b) := by
  funext w
  rw [atZero_star]
  simp [atZero]

@[simp] theorem one_star (n : ℤ) (u : List L → A) : S.star n (atZero 1) u = u := by
  funext w
  rw [atZero_star, one_mul]

@[simp] theorem star_one (u : List L → A) : S.star 0 u (atZero 1) = u := by
  funext w
  rw [star_atZero, mul_one]

theorem add_star (n : ℤ) (u v z : List L → A) :
    S.star n (u + v) z = S.star n u z + S.star n v z := by
  funext w
  simp only [star, Pi.add_apply, add_mul, smul_add, splits_add]

theorem star_add (n : ℤ) (u v z : List L → A) :
    S.star n u (v + z) = S.star n u v + S.star n u z := by
  funext w
  simp only [star, Pi.add_apply, mul_add, smul_add, splits_add]

@[simp] theorem zero_star (n : ℤ) (u : List L → A) : S.star n 0 u = 0 := by
  funext w
  simp [star]

@[simp] theorem star_zero (n : ℤ) (u : List L → A) : S.star n u 0 = 0 := by
  funext w
  simp [star]

theorem sub_star (n : ℤ) (u v z : List L → A) :
    S.star n (u - v) z = S.star n u z - S.star n v z := by
  rw [eq_sub_iff_add_eq, ← add_star, sub_add_cancel]

theorem star_sub (n : ℤ) (u v z : List L → A) :
    S.star n u (v - z) = S.star n u v - S.star n u z := by
  rw [eq_sub_iff_add_eq, ← star_add, sub_add_cancel]

/-- The convolution product is associative. Here `m` and `n` are the degrees of `v` and `z`. -/
theorem star_assoc (m n : ℤ) (u v z : List L → A) :
    S.star n (S.star m u v) z = S.star (m + n) u (S.star n v z) := by
  funext w
  let F (i j k : ℕ) (_ : i + j + k = w.length) :=
    koszul ((m + n) * S.wordDegree (w.take i)) •
      (u (w.take i) * (koszul (n * S.wordDegree ((w.drop i).take j)) •
        (v ((w.drop i).take j) * z (w.drop (i + j)))))
  refine Eq.trans ?_ ((splits_assoc F).trans ?_)
  · rw [star]
    apply splits_congr
    intro l k hl
    rw [star, List.length_take, min_eq_left (show l ≤ w.length by omega), splits_mul, smul_splits]
    apply splits_congr
    intro i j hij
    subst l
    dsimp only [F]
    rw [List.take_take, min_eq_left (Nat.le_add_right i j), List.drop_take,
      Nat.add_sub_cancel_left, List.take_add, wordDegree_append, smul_mul_assoc,
      mul_smul_comm, smul_smul, smul_smul, ← koszul_add, ← koszul_add, mul_assoc]
    congr 2
    ring
  · rw [star]
    apply splits_congr
    intro i l hi
    rw [star, List.length_drop, show w.length - i = l by omega, mul_splits, smul_splits]
    apply splits_congr
    intro j k _
    rw [List.drop_drop]

theorem star_degree {m n : ℤ} {u v : List L → A}
    (hu : S.Homogeneous C m u) (hv : S.Homogeneous C n v) :
    S.Homogeneous C (m + n) (S.star n u v) := by
  intro w
  refine splits_mem _ fun i j _ => (C.grade _).zsmul_mem ?_ _
  have h := S.wordDegree_append (w.take i) (w.drop i)
  rw [List.take_append_drop] at h
  rw [show m + n + S.wordDegree w =
      m + S.wordDegree (w.take i) + (n + S.wordDegree (w.drop i)) by omega]
  exact C.mul_mem (hu _) (hv _)

theorem atZero_degree {a : A} (ha : a ∈ C.grade 0) : S.Homogeneous C 0 (atZero a) := by
  intro w
  cases w with
  | nil => simpa [atZero, wordDegree] using ha
  | cons => simp [atZero]

/-- The collections which vanish on all words of length less than `k`. -/
def lengthLevel (k : ℕ) : AddSubgroup (List L → A) where
  carrier := {u | ∀ w, w.length < k → u w = 0}
  zero_mem' _ _ := rfl
  add_mem' := by
    intro u v hu hv w hw
    rw [Pi.add_apply, hu w hw, hv w hw, zero_add]
  neg_mem' := by
    intro u hu w hw
    rw [Pi.neg_apply, hu w hw, neg_zero]

/-- The collections are complete for the filtration by word length. A sequence of collections whose
differences vanish on longer and longer words has a unique limit. -/
theorem length_complete (z : ℕ → List L → A)
    (hz : ∀ i j, i ≤ j → z j - z i ∈ lengthLevel i) :
    ∃! u : List L → A, ∀ i, u - z i ∈ lengthLevel i := by
  refine ⟨fun w => z (w.length + 1) w, ?_, ?_⟩
  · intro i w hw
    have h := hz (w.length + 1) i hw w (Nat.lt_succ_self _)
    exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm
  · intro u hu
    funext w
    exact sub_eq_zero.mp (hu (w.length + 1) w (Nat.lt_succ_self _))

theorem star_order {i j : ℕ} {u v : List L → A} (n : ℤ)
    (hu : u ∈ lengthLevel i) (hv : v ∈ lengthLevel j) :
    S.star n u v ∈ lengthLevel (i + j) := by
  intro w hw
  unfold star
  apply splits_eq_zero
  intro a b h
  by_cases ha : a < i
  · rw [hu _ (by rw [List.length_take]; omega), zero_mul, smul_zero]
  · rw [hv _ (by rw [List.length_drop]; omega), mul_zero, smul_zero]

/-- The powers of a collection of degree zero for the convolution product. -/
def power (x : List L → A) : ℕ → List L → A
  | 0 => atZero 1
  | k + 1 => S.star 0 (power x k) x

theorem power_order {x : List L → A} (hx : x [] = 0) (k : ℕ) :
    S.power x k ∈ lengthLevel k := by
  induction k with
  | zero => exact fun w h => (Nat.not_lt_zero _ h).elim
  | succ k ih =>
    rw [power]
    refine S.star_order 0 ih ?_
    intro w hw
    cases w with
    | nil => exact hx
    | cons => simp at hw

theorem power_degree {x : List L → A} (hx : S.Homogeneous C 0 x) (k : ℕ) :
    S.Homogeneous C 0 (S.power x k) := by
  induction k with
  | zero => exact S.atZero_degree C.one_mem
  | succ k ih => exact S.star_degree ih hx

theorem assoc₀ (u v z : List L → A) :
    S.star 0 (S.star 0 u v) z = S.star 0 u (S.star 0 v z) :=
  S.star_assoc 0 0 u v z

theorem star_power (x : List L → A) (k : ℕ) :
    S.star 0 x (S.power x k) = S.power x (k + 1) := by
  induction k with
  | zero => simp [power]
  | succ k ih =>
    rw [power, ← assoc₀, ih]
    rfl

/-- The sum of the first `N` powers of `x`, starting with the unit. -/
def partialSum (x : List L → A) (N : ℕ) : List L → A :=
  ∑ j ∈ Finset.range N, S.power x j

theorem partialSum_succ (x : List L → A) (N : ℕ) :
    S.partialSum x (N + 1) = S.partialSum x N + S.power x N :=
  Finset.sum_range_succ _ _

theorem partialSum_right (x : List L → A) (N : ℕ) :
    S.star 0 (S.partialSum x N) (atZero 1 - x) = atZero 1 - S.power x N := by
  induction N with
  | zero => simp [partialSum, power]
  | succ N ih =>
    have hnext : S.star 0 (S.power x N) x = S.power x (N + 1) := rfl
    rw [partialSum_succ, add_star, ih, star_sub, star_one, hnext]
    abel

theorem partialSum_left (x : List L → A) (N : ℕ) :
    S.star 0 (atZero 1 - x) (S.partialSum x N) = atZero 1 - S.power x N := by
  induction N with
  | zero => simp [partialSum, power]
  | succ N ih =>
    rw [partialSum_succ, star_add, ih, sub_star, one_star, star_power]
    abel

/-- The geometric series of a collection `x` which vanishes on the empty word. The value on a word
of length `k` is the sum of the powers of `x` of exponent at most `k`, since the higher powers
vanish on this word. -/
def geometric (x : List L → A) (w : List L) : A :=
  S.partialSum x (w.length + 1) w

theorem geometric_degree {x : List L → A} (hx : S.Homogeneous C 0 x) :
    S.Homogeneous C 0 (S.geometric x) := by
  intro w
  simp only [geometric, partialSum, Finset.sum_apply]
  exact (C.grade _).sum_mem fun j _ => S.power_degree hx j w

theorem geometric_stable {x : List L → A} (hx : x [] = 0) (w : List L) {N : ℕ}
    (hN : w.length < N) : S.geometric x w = S.partialSum x N w := by
  simp only [geometric, partialSum, Finset.sum_apply]
  refine Finset.sum_subset (Finset.range_mono hN) fun i _ hi => S.power_order hx i w ?_
  rw [Finset.mem_range] at hi
  omega

theorem geometric_converges {x : List L → A} (hx : x [] = 0) (N : ℕ) :
    S.geometric x - S.partialSum x N ∈ lengthLevel N :=
  fun w hw => sub_eq_zero.mpr (S.geometric_stable hx w hw)

/-- If `x` vanishes on the empty word, then the geometric series of `x` is a two-sided inverse of
`1 - x` for the convolution product. -/
theorem geometric_inverse {x : List L → A} (hx : x [] = 0) :
    S.star 0 (S.geometric x) (atZero 1 - x) = atZero 1 ∧
      S.star 0 (atZero 1 - x) (S.geometric x) = atZero 1 := by
  constructor
  · funext w
    calc
      _ = S.star 0 (S.partialSum x (w.length + 1)) (atZero 1 - x) w := by
        unfold star
        apply splits_congr
        intro i j _
        rw [S.geometric_stable hx _ (N := w.length + 1) (by rw [List.length_take]; omega)]
      _ = _ := by rw [partialSum_right, Pi.sub_apply, S.power_order hx _ w (by omega), sub_zero]
  · funext w
    calc
      _ = S.star 0 (atZero 1 - x) (S.partialSum x (w.length + 1)) w := by
        unfold star
        apply splits_congr
        intro i j _
        rw [S.geometric_stable hx _ (N := w.length + 1) (by rw [List.length_drop]; omega)]
      _ = _ := by rw [partialSum_left, Pi.sub_apply, S.power_order hx _ w (by omega), sub_zero]

/-- The inverse of a collection `u` of degree zero, where `v` is the inverse of the value of `u` on
the empty word. The product `v ⋆ u` is one on the empty word, hence its inverse is a geometric
series. The inverse of `u` is the product of this series with `v`. -/
def barInverse (u : List L → A) (v : A) : List L → A :=
  S.star 0 (S.geometric (atZero 1 - S.star 0 (atZero v) u)) (atZero v)

/-- A collection of degree zero has a two-sided inverse of degree zero for the convolution product,
if its value on the empty word has such an inverse. -/
theorem inverse {u : List L → A} {v : A} (hu : S.Homogeneous C 0 u)
    (hv : Inverse C (u []) v) :
    S.Homogeneous C 0 (S.barInverse u v) ∧
      S.star 0 (S.barInverse u v) u = atZero 1 ∧ S.star 0 u (S.barInverse u v) = atZero 1 := by
  let y := S.star 0 (atZero v) u
  let x := atZero 1 - y
  have hv₀ := S.atZero_degree hv.degree
  have hy : S.Homogeneous C 0 y := S.star_degree hv₀ hu
  have hx₀ : S.Homogeneous C 0 x :=
    fun w => (C.grade _).sub_mem (S.atZero_degree C.one_mem w) (hy w)
  have hx : x [] = 0 := by
    simp [x, y, atZero, hv.left]
  have inv := S.geometric_inverse hx
  rw [show atZero 1 - x = y from sub_sub_cancel _ _] at inv
  have recover : S.star 0 (atZero (u [])) y = u := by
    unfold y
    rw [← assoc₀, atZero_mul, hv.right, one_star]
  refine ⟨S.star_degree (S.geometric_degree hx₀) hv₀, ?_, ?_⟩
  · change S.star 0 (S.star 0 (S.geometric x) (atZero v)) u = _
    rw [assoc₀]
    exact inv.1
  · calc
      _ = S.star 0 (S.star 0 (atZero (u [])) y)
          (S.star 0 (S.geometric x) (atZero v)) :=
        congrArg (fun z => S.star 0 z (S.barInverse u v)) recover.symm
      _ = _ := by
        rw [assoc₀, ← S.assoc₀ y, inv.2, one_star, atZero_mul, hv.right]

/-! ## Closedness of the inverse -/

/-- The bar differential of the source is a coderivation for the decomposition of words. The
identity is stated after evaluation on an arbitrary function `G` of two words. The differential acts
on the left part and on the right part of a word, and the second term has the sign for passing the
suspended left part. The bar differential of a dg category has this property, see
`Letters.coderivation` in `GlobalResolutions.BarLetters`. -/
def Coderivation (A : Type*) [Ring A] : Prop :=
  ∀ (G : List L → List L → A) (w : List L),
    S.pre (fun t => splits t.length fun i _ _ => G (t.take i) (t.drop i)) w =
      splits w.length fun i _ _ =>
        S.pre (fun l => G l (w.drop i)) (w.take i) +
          koszul (S.wordDegree (w.take i)) • S.pre (G (w.take i)) (w.drop i)

/-- The product rule for the composition with the bar differential. -/
theorem pre_star (hc : S.Coderivation A) (u v : List L → A) :
    S.pre (S.star 0 u v) = S.star 0 (S.pre u) v + S.star 1 u (S.pre v) := by
  funext w
  have h := hc (fun l r => u l * v r) w
  unfold star
  simp only [zero_mul, koszul_zero, one_smul, one_mul, Pi.add_apply]
  rw [h, ← splits_add]
  apply splits_congr
  intro i j _
  have hl := (S.map_pre (AddMonoidHom.mulRight (v (w.drop i))) u (w.take i)).symm
  have hr := (S.map_pre (AddMonoidHom.mulLeft (u (w.take i))) v (w.drop i)).symm
  exact congrArg₂ (· + ·) hl (congrArg (koszul (S.wordDegree (w.take i)) • ·) hr)

/-- The product rule for the convolution differential on collections of degree zero. -/
theorem diff_star (hc : S.Coderivation A) {u v : List L → A}
    (hu : S.Homogeneous C 0 u) (hv : S.Homogeneous C 0 v) :
    S.diff C 0 (S.star 0 u v) =
      S.star 0 (S.diff C 0 u) v + S.star 1 u (S.diff C 0 v) := by
  have h : (fun w => C.δ (S.star 0 u v w)) =
      S.star 0 (fun w => C.δ (u w)) v + S.star 1 u (fun w => C.δ (v w)) := by
    funext w
    simp only [star, zero_mul, koszul_zero, one_smul, one_mul, Pi.add_apply, map_splits]
    rw [← splits_add]
    apply splits_congr
    intro i j _
    simpa only [zero_add] using C.δ_mul (hu (w.take i)) (hv (w.drop i))
  have expand (x : List L → A) :
      S.diff C 0 x = (fun w => C.δ (x w)) - S.pre x := by
    funext w
    rw [diff, koszul_zero, one_smul]
    rfl
  rw [expand, expand, expand, h, S.pre_star hc, sub_star, star_sub]
  abel

/-- The product rule for the twisted differential and the composition of two transformations of
degree zero. -/
theorem D_star (hc : S.Coderivation A) (l r t : List L → A) {u v : List L → A}
    (hu : S.Homogeneous C 0 u) (hv : S.Homogeneous C 0 v) :
    S.D C l t 0 (S.star 0 u v) =
      S.star 0 (S.D C l r 0 u) v + S.star 1 u (S.D C r t 0 v) := by
  have expand (a b x : List L → A) :
      S.D C a b 0 x = S.diff C 0 x + S.star 0 a x - S.star 1 x b := by
    funext w
    rw [D, koszul_zero, one_smul]
    rfl
  rw [expand, expand, expand, S.diff_star hc hu hv]
  simp only [add_star, sub_star, star_add, star_sub, star_assoc, zero_add, add_zero]
  abel

/-- The identity transformation is closed. -/
theorem D_one (hc : S.Coderivation A) (l : List L → A) :
    S.D C l l 0 (atZero 1) = 0 := by
  have h₁ := S.atZero_degree C.one_mem
  have h := S.D_star hc l l l h₁ h₁
  rw [one_star, star_one, one_star] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- The inverse of a closed transformation of degree zero is closed. -/
theorem inverse_closed (hc : S.Coderivation A) {l r u : List L → A} {v : A}
    (hu : S.Homogeneous C 0 u) (hv : Inverse C (u []) v) (hclosed : S.D C l r 0 u = 0) :
    S.D C r l 0 (S.barInverse u v) = 0 := by
  obtain ⟨hg, hl, hr⟩ := S.inverse hu hv
  have h := S.D_star hc l r l hu hg
  rw [hr, S.D_one hc, hclosed, zero_star, zero_add] at h
  calc
    _ = S.star 1 (S.star 0 (S.barInverse u v) u) (S.D C r l 0 (S.barInverse u v)) := by
      rw [hl, one_star]
    _ = 0 := by rw [star_assoc, zero_add, ← h, star_zero]

end Bar

/-- If the value of the transformation of an edge on the empty word has a two-sided inverse of
degree zero, then the transformation has a two-sided inverse of degree zero for the convolution
product. -/
theorem Prisms.edge_inverse (H : Prisms X C E) {S : Bar L} (F : S.Family C) (τ : X _⦋1⦌) {v : B}
    (hv : Inverse E (H.T F τ []) v) :
    S.Homogeneous E 0 (S.barInverse (H.T F τ) v) ∧
      S.star 0 (S.barInverse (H.T F τ) v) (H.T F τ) = Bar.atZero 1 ∧
      S.star 0 (H.T F τ) (S.barInverse (H.T F τ) v) = Bar.atZero 1 :=
  S.inverse (by simpa using H.degree F τ) hv

/-- The inverse of the transformation of an edge is closed. It is a transformation from the functor
at the first vertex to the functor at the last vertex. -/
theorem Prisms.edge_inverse_closed (H : Prisms X C E) {S : Bar L} (F : S.Family C) (τ : X _⦋1⦌)
    (hc : S.Coderivation B) {v : B} (hv : Inverse E (H.T F τ []) v) :
    S.D E (H.T F (last τ)) (H.T F (first τ)) 0 (S.barInverse (H.T F τ) v) = 0 :=
  S.inverse_closed hc (by simpa using H.degree F τ) hv (H.edge_closed F τ)

/-! ## Identity slots in positive bar arity -/

namespace Bar

/-- The collection vanishes on all words with a letter which satisfies `isUnit`. In the
applications these letters are the identity morphisms of the source. -/
def Normalized (isUnit : L → Prop) (u : List L → A) : Prop :=
  ∀ w, (∃ l ∈ w, isUnit l) → u w = 0

variable {isUnit : L → Prop} {u v : List L → A} (S : Bar L)

theorem atZero_normalized (a : A) : Normalized isUnit (atZero a) := by
  intro w h
  cases w with
  | nil => simp at h
  | cons => simp [atZero]

theorem star_normalized (n : ℤ) (hu : Normalized isUnit u) (hv : Normalized isUnit v) :
    Normalized isUnit (S.star n u v) := by
  rintro w ⟨x, hx, hunit⟩
  unfold star
  apply splits_eq_zero
  intro i j _
  have h : x ∈ w.take i ++ w.drop i := by rwa [List.take_append_drop]
  rcases List.mem_append.mp h with hl | hr
  · rw [hu _ ⟨x, hl, hunit⟩, zero_mul, smul_zero]
  · rw [hv _ ⟨x, hr, hunit⟩, mul_zero, smul_zero]

theorem inverse_normalized (hu : Normalized isUnit u) (a : A) :
    Normalized isUnit (S.barInverse u a) := by
  let x := atZero 1 - S.star 0 (atZero a) u
  have hx : Normalized isUnit x := by
    intro w h
    dsimp only [x, Pi.sub_apply]
    rw [atZero_normalized _ w h, S.star_normalized 0 (atZero_normalized _) hu w h, sub_self]
  have hp (k : ℕ) : Normalized isUnit (S.power x k) := by
    induction k with
    | zero => exact atZero_normalized _
    | succ k ih => exact S.star_normalized 0 ih hx
  apply S.star_normalized 0 _ (atZero_normalized _)
  intro w h
  simp only [geometric, partialSum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => hp i w h

end Bar

end GlobalResolutions.HigherCoherence
