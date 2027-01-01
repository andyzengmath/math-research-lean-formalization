module

public import GlobalResolutions.HomologicalAlgebroids

/-!
# Families of Taylor maps and morphisms of coalgebras

Let `A` be a commutative algebra over `ℝ`, and let `G i` and `G' i`, for `i ≥ 0`, be modules over
`A`. An `∞`-morphism from the complex of the modules `G i` to the complex of the modules `G' i` has
Taylor maps `F_r` with `r ≥ 1` inputs. They are linear over `A` in each input, they are graded
antisymmetric, and `F_r` has degree `r - 1`. The structure `TaylorLaw` consists of these laws. All
Taylor maps together are one function on the lists of elements of the sum of the modules `G i`, as
for the brackets of an `L∞`-algebroid.

This file shows that every such family belongs to exactly one morphism of coalgebras. Conversely,
the Taylor maps of a morphism of coalgebras satisfy these laws if and only if the part of the
morphism with values in the letters is linear over `A` in each letter
(`CoalgebraMapLaw.taylorLaw_iff`). Let `σ` be the suspension, which raises the degree by one. The
words in the letters `σ x` form the graded symmetric coalgebra `Split ℝ G` with the unshuffle
coproduct. A morphism `Φ` from the words of the modules `G i` to the words of the modules `G' i` is
a linear map of degree zero which is compatible with the coproducts, the counits and the empty words
(`CoalgebraMapLaw`). Its Taylor maps are given by the part `pr Φ` with values in the letters:

`σ F_r(x_1, …, x_r) = (-1) ^ (∑ (r - k) |x_k|) pr Φ (σ x_1 ⋯ σ x_r)`.

This is the same sign as in the relation between the brackets `l_n` and their coderivation. It
changes the symmetry of the words to the graded antisymmetry of the Taylor maps.

A morphism between coalgebras of words is determined by its Taylor maps, and every family with the
laws belongs to exactly one morphism of coalgebras (`TaylorLaw.existsUnique_coalgebraMap`). The
value of this morphism on a word is a sum over the partitions of the word into nonempty parts, in
which the Taylor maps are applied to the parts. The existence is taken from the package `HolFol`,
where this sum is the map `GSym.expo`.

## Main definitions

* `TaylorLaw A F`: the laws of the Taylor maps of an `∞`-morphism.
* `TaylorLaw.component`: the linear map on the words with values in the letters for a family `F`.
* `CoalgebraMapLaw Φ`: the morphisms of graded coalgebras.
* `taylorMapsOf Φ`: the Taylor maps of `Φ`.
* `TaylorLaw.coalgebraMap`: the morphism of coalgebras for a family `F`.

## Main results

* `CoalgebraMapLaw.ext`: a morphism of coalgebras is determined by its part with values in the
  letters.
* `TaylorLaw.existsUnique_coalgebraMap`: a family with the laws belongs to exactly one morphism of
  coalgebras.
* `CoalgebraMapLaw.taylorLaw_iff`: the Taylor maps of a morphism of coalgebras satisfy the laws if
  and only if its part with values in the letters is linear over `A` in each letter.
-/

@[expose] public section

open DirectSum HolFol
open GlobalResolutions.Kernel.Balanced
open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

/-! ### Signs in the lists of inputs -/

section Decalage

variable {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

/-- The product of the letters of homogeneous inputs with the signs of the décalage. -/
theorem mixedWord_decalageInputs (w : List (Σ i, G i)) :
    mixedWord ℝ G (decalageInputs G 0 (slotInputs G w)) =
      koszul (decalage (slotDegrees w)) • wordValue ℝ w := by
  induction w with
  | nil => simp [slotInputs, slotDegrees, decalage, decalageInputs, mixedWord]
  | cons x w ih =>
    obtain ⟨i, x⟩ := x
    have h : slotInputs G (⟨i, x⟩ :: w) = DirectSum.of G i x :: slotInputs G w := rfl
    have hd : decalage (slotDegrees (⟨i, x⟩ :: w)) =
        (w.length : ℤ) * i + decalage (slotDegrees w) := by
      simp [slotDegrees, decalage]
    have hl : (slotInputs G w).length = w.length := List.length_map _
    rw [h, decalageInputs, mixedWord_cons, ih, Nat.add_zero, hl, slotSign_of, map_zsmul,
      linearPart_of, wordValue_cons, smul_mul_smul_comm, hd, koszul_add]

/-- The last input gets no sign. -/
theorem slotSign_zero (x : ⨁ i, G i) : slotSign G 0 x = x := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero]
  | of i x => rw [slotSign_of, Nat.cast_zero, zero_mul, koszul_zero, one_smul]
  | add x y hx hy => rw [map_add, hx, hy]

/-- The signs of the décalage are linear over the coefficient ring. -/
theorem slotSign_smul {A : Type*} [CommRing A] [∀ i, Module A (G i)] (k : ℕ) (a : A)
    (x : ⨁ i, G i) : slotSign G k (a • x) = a • slotSign G k x := by
  induction x using DirectSum.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
  | of i x =>
    have hs : a • DirectSum.of G i x = DirectSum.of G i (a • x) :=
      ((DirectSum.lof A ℕ G i).map_smul a x).symm
    rw [hs, slotSign_of, slotSign_of, smul_comm a, hs]

end Decalage

/-! ### The laws of the Taylor maps -/

section TaylorLaw

variable (A : Type*) [CommRing A] [Algebra ℝ A]
  {G G' : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] [∀ i, Module ℝ (G i)]
  [∀ i, IsScalarTower ℝ A (G i)] [∀ i, AddCommGroup (G' i)] [∀ i, Module A (G' i)]
  [∀ i, Module ℝ (G' i)] [∀ i, IsScalarTower ℝ A (G' i)]

/-- **The laws of the Taylor maps of an `∞`-morphism.** The value of `F` on a list of `r` elements
of the sum of the modules `G i` is the value of the Taylor map `F_r`. -/
structure TaylorLaw (F : List (⨁ i, G i) → ⨁ i, G' i) : Prop where
  /-- There is no Taylor map without inputs. -/
  empty : F [] = 0
  /-- The Taylor maps are additive in each input. -/
  add : ∀ (v w : List (⨁ i, G i)) (x y : ⨁ i, G i),
    F (v ++ (x + y) :: w) = F (v ++ x :: w) + F (v ++ y :: w)
  /-- The Taylor maps are linear over `A` in each input. -/
  smul : ∀ (v w : List (⨁ i, G i)) (a : A) (x : ⨁ i, G i),
    F (v ++ (a • x) :: w) = a • F (v ++ x :: w)
  /-- The Taylor maps are graded antisymmetric: an exchange of two neighbours of the degrees `i` and
  `j` gives the sign `-(-1) ^ (i j)`. -/
  swap : ∀ (v w : List (⨁ i, G i)) (i j : ℕ) (x : G i) (y : G j),
    F (v ++ DirectSum.of G i x :: DirectSum.of G j y :: w) =
      -koszul ((i : ℤ) * j) • F (v ++ DirectSum.of G j y :: DirectSum.of G i x :: w)
  /-- The Taylor map with `r` inputs has degree `r - 1`. -/
  slot : ∀ (w : List (Σ i, G i)) (i : ℕ), (i : ℤ) ≠ (slotDegrees w).sum + w.length - 1 →
    F (slotInputs G w) i = 0

variable {A} {F : List (⨁ i, G i) → ⨁ i, G' i}

namespace TaylorLaw

/-- The Taylor maps are linear over `ℝ` in each input. -/
theorem smul_real (h : TaylorLaw A F) (v w : List (⨁ i, G i)) (r : ℝ) (x : ⨁ i, G i) :
    F (v ++ (r • x) :: w) = r • F (v ++ x :: w) := by
  have h₁ := h.smul v w (algebraMap ℝ A r) x
  rwa [algebraMap_smul, algebraMap_smul] at h₁

/-- The Taylor maps are linear over the integers in each input. -/
theorem zsmul (h : TaylorLaw A F) (v w : List (⨁ i, G i)) (a : ℤ) (x : ⨁ i, G i) :
    F (v ++ (a • x) :: w) = a • F (v ++ x :: w) := by
  simpa only [Int.cast_smul_eq_zsmul] using h.smul_real v w a x

omit [Algebra ℝ A] [∀ i, Module ℝ (G i)] [∀ i, IsScalarTower ℝ A (G i)] [∀ i, Module ℝ (G' i)]
  [∀ i, IsScalarTower ℝ A (G' i)] in
/-- The values of the Taylor maps with at least two inputs have no component in `G' 0`, because they
have positive degree. -/
theorem apply_zero (h : TaylorLaw A F) (w : List (⨁ i, G i)) (hw : 2 ≤ w.length) : F w 0 = 0 := by
  refine eq_of_slotInputs (F := fun w => F w 0) (H := fun _ => 0)
    (fun v w x y => congrArg (fun z : ⨁ i, G' i => z 0) (h.add v w x y))
    (fun _ _ _ _ => (add_zero 0).symm) (fun v hv => h.slot v 0 ?_) w rfl
  have h₁ := inputWeight_ge_length v
  rw [inputWeight_slots] at h₁
  omega

/-- With the signs of the décalage the Taylor maps are graded symmetric for the degrees of the
suspension. -/
theorem mixedWordLaw (h : TaylorLaw A F) :
    MixedWordLaw ℝ G (⨁ i, G' i) fun w => F (decalageInputs G 0 w) where
  add v w x y := by
    simp only [decalageInputs_append, List.length_cons, decalageInputs, map_add, h.add]
  smul v w a x := by
    simp only [decalageInputs_append, List.length_cons, decalageInputs, map_smul, h.smul_real]
  swap v w i j x y := by
    rw [koszul_degree_mul]
    exact apply_decalageInputs_swap h.zsmul i j x y _ (fun u z => h.swap u z i j x y) v w

/-- **The component of a family of Taylor maps.** This is the linear map on the words whose value on
the word `σ x_1 ⋯ σ x_r` is `(-1) ^ (∑ (r - k) |x_k|) F_r(x_1, …, x_r)`. -/
def component (h : TaylorLaw A F) : Split ℝ G →ₗ[ℝ] ⨁ i, G' i :=
  ((mixedWord_lift_iff ℝ G _ _).mpr h.mixedWordLaw).choose

/-- The component on the word `σ x₁ ⋯ σ xₙ` is the Taylor map with the signs of the décalage. -/
theorem component_mixed (h : TaylorLaw A F) (w : List (⨁ i, G i)) :
    h.component (mixedWord ℝ G w) = F (decalageInputs G 0 w) :=
  ((mixedWord_lift_iff ℝ G _ _).mpr h.mixedWordLaw).choose_spec.1 w

/-- The Taylor maps in terms of the component. -/
theorem component_decalage (h : TaylorLaw A F) (w : List (⨁ i, G i)) :
    h.component (mixedWord ℝ G (decalageInputs G 0 w)) = F w := by
  rw [component_mixed, decalageInputs_involutive G 0 w]

/-- The component is determined by the Taylor maps. -/
theorem component_unique (h : TaylorLaw A F) {f : Split ℝ G →ₗ[ℝ] ⨁ i, G' i}
    (hf : ∀ w, f (mixedWord ℝ G (decalageInputs G 0 w)) = F w) : f = h.component :=
  ((mixedWord_lift_iff ℝ G _ _).mpr h.mixedWordLaw).unique
    (fun w => by rw [← hf, decalageInputs_involutive G 0 w]) h.component_mixed

/-- The component on a word of homogeneous elements, with the sign of the décalage. -/
theorem component_slots (h : TaylorLaw A F) (w : List (Σ i, G i)) :
    h.component (wordValue ℝ w) = koszul (decalage (slotDegrees w)) • F (slotInputs G w) := by
  rw [← h.component_decalage, mixedWord_decalageInputs, map_zsmul, smul_smul, koszul_sq, one_smul]

/-- The component is zero on the empty word. -/
theorem component_one (h : TaylorLaw A F) : h.component 1 = 0 := by
  have h₁ := h.component_slots []
  rwa [wordValue_nil, slotInputs, List.map_nil, h.empty, smul_zero] at h₁

/-- The component on one letter is the unary Taylor map. -/
theorem component_linearPart (h : TaylorLaw A F) (x : ⨁ i, G i) :
    h.component (linearPart ℝ G x) = F [x] := by
  have h₁ := h.component_mixed [x]
  rwa [mixedWord_cons, mixedWord, List.map_nil, List.prod_nil, mul_one, decalageInputs,
    List.length_nil, Nat.add_zero, slotSign_zero] at h₁

/-- The component has degree zero. -/
theorem component_degree (h : TaylorLaw A F) {d : ℤ} {z : Split ℝ G} (hz : Homogeneous ℝ G d z) :
    Homogeneous ℝ G' d (linearPart ℝ G' (h.component z)) := by
  refine hz.word_induction
    (P := fun p x => Homogeneous ℝ G' p (linearPart ℝ G' (h.component x))) ?_ ?_ ?_ ?_
  · intro p
    rw [map_zero, map_zero]
    exact .zero _
  · intro w
    rw [homogeneous_linearPart_iff]
    intro i hi
    rw [degree, inputWeight_slots] at hi
    rw [h.component_slots, DirectSum.smul_apply, h.slot w i (by omega), smul_zero]
  · intro c _ _ hx
    rw [map_smul, map_smul]
    exact hx.smul c
  · intro _ _ _ hx hy
    rw [map_add, map_add]
    exact hx.add hy

/-- The unary map commutes with the signs, because it has degree zero. -/
theorem apply_slotSign (h : TaylorLaw A F) (k : ℕ) (x : ⨁ i, G i) :
    F [slotSign G k x] = slotSign G' k (F [x]) := by
  induction x using DirectSum.induction_on with
  | zero =>
    have h₀ : F [0] = 0 := by
      have h₁ := h.smul [] [] 0 0
      rwa [zero_smul, zero_smul] at h₁
    rw [map_zero, h₀, map_zero]
  | add x y hx hy =>
    have h₁ (u v : ⨁ i, G i) : F [u + v] = F [u] + F [v] := h.add [] [] u v
    rw [map_add, h₁, h₁, map_add, hx, hy]
  | of i x =>
    have h₁ : F [koszul ((k : ℤ) * i) • DirectSum.of G i x] =
        koszul ((k : ℤ) * i) • F [DirectSum.of G i x] := h.zsmul [] [] _ _
    rw [slotSign_of, h₁, slotSign_of_support G' k i]
    intro j hj
    exact h.slot [⟨i, x⟩] j (by simpa [slotDegrees] using hj)

/-- The component is linear over `A` in each letter. -/
theorem component_mul_smul_mul (h : TaylorLaw A F) (a : A) (x : ⨁ i, G i) (z z' : Split ℝ G) :
    h.component (z * (linearPart ℝ G (a • x) * z')) =
      a • h.component (z * (linearPart ℝ G x * z')) := by
  let L : (⨁ i, G' i) →ₗ[ℝ] ⨁ i, G' i := Algebra.lsmul ℝ ℝ (⨁ i, G' i) a
  refine LinearMap.congr_fun
    (f := h.component ∘ₗ LinearMap.mulRight ℝ (linearPart ℝ G (a • x) * z'))
    (g := L ∘ₗ h.component ∘ₗ LinearMap.mulRight ℝ (linearPart ℝ G x * z'))
    (word_ext ℝ G _ fun v => ?_) z
  refine LinearMap.congr_fun
    (f := h.component ∘ₗ LinearMap.mulLeft ℝ (wordValue ℝ v) ∘ₗ
      LinearMap.mulLeft ℝ (linearPart ℝ G (a • x)))
    (g := L ∘ₗ h.component ∘ₗ LinearMap.mulLeft ℝ (wordValue ℝ v) ∘ₗ
      LinearMap.mulLeft ℝ (linearPart ℝ G x)) (word_ext ℝ G _ fun w => ?_) z'
  change h.component (wordValue ℝ v * (linearPart ℝ G (a • x) * wordValue ℝ w)) =
    a • h.component (wordValue ℝ v * (linearPart ℝ G x * wordValue ℝ w))
  rw [← mixedWord_map_of, ← mixedWord_map_of, ← mixedWord_cons, ← mixedWord_cons,
    ← mixedWord_append, ← mixedWord_append, component_mixed, component_mixed,
    decalageInputs_append, decalageInputs_append, decalageInputs, decalageInputs, slotSign_smul]
  exact h.smul _ _ a _

/-- The component is linear over `A` in the first letter. -/
theorem component_smul_mul (h : TaylorLaw A F) (a : A) (x : ⨁ i, G i) (z : Split ℝ G) :
    h.component (linearPart ℝ G (a • x) * z) = a • h.component (linearPart ℝ G x * z) := by
  simpa only [one_mul] using h.component_mul_smul_mul a x 1 z

omit [Algebra ℝ A] [∀ i, IsScalarTower ℝ A (G i)] [∀ i, IsScalarTower ℝ A (G' i)] in
/-- A linear map `f` on the words with values in the sum of the modules `G' i` gives a family with
the laws if it is zero on the empty word, if it has degree zero, and if it is linear over `A` in
each letter. -/
theorem of_component {f : Split ℝ G →ₗ[ℝ] ⨁ i, G' i} (one : f 1 = 0)
    (hf : ∀ {d : ℤ} {z : Split ℝ G}, Homogeneous ℝ G d z →
      Homogeneous ℝ G' d (linearPart ℝ G' (f z)))
    (hs : ∀ (z z' : Split ℝ G) (a : A) (x : ⨁ i, G i),
      f (z * (linearPart ℝ G (a • x) * z')) = a • f (z * (linearPart ℝ G x * z'))) :
    TaylorLaw A fun w => f (mixedWord ℝ G (decalageInputs G 0 w)) where
  empty := one
  add v w x y := by
    simp only [decalageInputs_append, List.length_cons, decalageInputs, map_add, mixedWord_append,
      mixedWord_cons, add_mul, mul_add]
  smul v w a x := by
    simp only [decalageInputs_append, List.length_cons, decalageInputs, slotSign_smul,
      mixedWord_append, mixedWord_cons, hs]
  swap v w i j x y := by
    have hL := mixedWordLaw_of_linear ℝ G (⨁ i, G' i) f
    have hz (v w : List (⨁ i, G i)) (a : ℤ) (x : ⨁ i, G i) :
        f (mixedWord ℝ G (v ++ (a • x) :: w)) = a • f (mixedWord ℝ G (v ++ x :: w)) := by
      simpa only [Int.cast_smul_eq_zsmul] using hL.smul v w (a : ℝ) x
    rw [neg_koszul_mul]
    exact apply_decalageInputs_swap (F := fun w => f (mixedWord ℝ G w)) hz i j x y _
      (fun u z => hL.swap u z i j x y) v w
  slot w i hi := by
    have h₁ := (homogeneous_linearPart_iff G' _ _).mp (hf (wordValue_homogeneous ℝ w)) i
      (by rw [degree, inputWeight_slots]; omega)
    rw [mixedWord_decalageInputs, map_zsmul, DirectSum.smul_apply, h₁, smul_zero]

end TaylorLaw

end TaylorLaw

/-! ### Maps of coalgebras -/

section CoalgebraMap

section Law

variable {G G' G'' : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]
  [∀ i, AddCommGroup (G' i)] [∀ i, Module ℝ (G' i)] [∀ i, AddCommGroup (G'' i)]
  [∀ i, Module ℝ (G'' i)]

/-- **Morphisms of graded coalgebras between the coalgebras of words.** The first two conditions say
that the morphism is reduced: it is the identity on the empty words, and it maps the words with at
least one letter to sums of such words. -/
structure CoalgebraMapLaw (Φ : Split ℝ G →ₗ[ℝ] Split ℝ G') : Prop where
  /-- The empty word is sent to the empty word. -/
  map_one : Φ 1 = 1
  /-- The map is compatible with the counits. -/
  constantTerm_apply : ∀ z, constantTerm ℝ G' (Φ z) = constantTerm ℝ G z
  /-- The map is compatible with the coproducts. -/
  coproduct_apply : ∀ z, coproduct G' (Φ z) = TensorProduct.map Φ Φ (coproduct G z)
  /-- The map has degree zero. -/
  homogeneous : ∀ {d : ℤ} {z : Split ℝ G}, Homogeneous ℝ G d z → Homogeneous ℝ G' d (Φ z)

/-- The identity is a morphism of coalgebras. -/
protected theorem CoalgebraMapLaw.id :
    CoalgebraMapLaw (LinearMap.id : Split ℝ G →ₗ[ℝ] Split ℝ G) where
  map_one := rfl
  constantTerm_apply _ := rfl
  coproduct_apply z := by rw [TensorProduct.map_id, LinearMap.id_apply, LinearMap.id_apply]
  homogeneous hz := hz

/-- The composition of two morphisms of coalgebras is a morphism of coalgebras. -/
theorem CoalgebraMapLaw.comp {Ψ : Split ℝ G' →ₗ[ℝ] Split ℝ G''} {Φ : Split ℝ G →ₗ[ℝ] Split ℝ G'}
    (hΨ : CoalgebraMapLaw Ψ) (hΦ : CoalgebraMapLaw Φ) : CoalgebraMapLaw (Ψ ∘ₗ Φ) where
  map_one := by rw [LinearMap.comp_apply, hΦ.map_one, hΨ.map_one]
  constantTerm_apply z := by
    rw [LinearMap.comp_apply, hΨ.constantTerm_apply, hΦ.constantTerm_apply]
  coproduct_apply z := by
    rw [LinearMap.comp_apply, hΨ.coproduct_apply, hΦ.coproduct_apply, TensorProduct.map_comp,
      LinearMap.comp_apply]
  homogeneous hz := hΨ.homogeneous (hΦ.homogeneous hz)

end Law

variable {A W W' : Type*} [CommRing A] [Algebra ℝ A] [AddCommGroup W] [Module ℝ W] [Module A W]
  [IsScalarTower ℝ A W] {𝓦 : GrModule (Cdga.ofComm ℝ A) W}
  [AddCommGroup W'] [Module ℝ W'] [Module A W'] [IsScalarTower ℝ A W']
  {𝓦' : GrModule (Cdga.ofComm ℝ A) W'}
  {G G' : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] [∀ i, Module ℝ (G i)]
  [∀ i, IsScalarTower ℝ A (G i)] [∀ i, AddCommGroup (G' i)] [∀ i, Module A (G' i)]
  [∀ i, Module ℝ (G' i)] [∀ i, IsScalarTower ℝ A (G' i)]
  (e : ∀ i : ℕ, G i ≃ₗ[A] 𝓦.baseGr (-(i + 1))) (neg : ∀ n, 0 ≤ n → 𝓦.gr n = ⊥)
  (e' : ∀ i : ℕ, G' i ≃ₗ[A] 𝓦'.baseGr (-(i + 1))) (neg' : ∀ n, 0 ≤ n → 𝓦'.gr n = ⊥)

/-- The isomorphism of the words commutes with the counits. -/
theorem counit_wordsEquiv (z : Split ℝ G) :
    GSym.counit 𝓦.gr (wordsEquiv e neg z) = constantTerm ℝ G z := by
  refine LinearMap.congr_fun (f := GSym.counit 𝓦.gr ∘ₗ (wordsEquiv e neg).toLinearMap)
    (g := (constantTerm ℝ G).toLinearMap) (word_ext ℝ G ℝ fun w => ?_) z
  rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgHom.toLinearMap_apply]
  cases w with
  | nil =>
    rw [wordValue_nil, map_one (wordsEquiv e neg), GSym.counit_one]
    exact (map_one (constantTerm ℝ G)).symm
  | cons x w =>
    obtain ⟨i, x⟩ := x
    rw [wordValue_cons, map_mul (wordsEquiv e neg), wordsEquiv_symbol, GSym.counit_ι_mul]
    exact ((map_mul (constantTerm ℝ G) _ _).trans (by rw [constantTerm_symbol, zero_mul])).symm

/-- The map of the words of the modules `G i` and `G' i` which corresponds to a map of the words of
`𝓦` and `𝓦'`. -/
def wordsConj (Ψ : GSym 𝓦.gr →ₗ[ℝ] GSym 𝓦'.gr) : Split ℝ G →ₗ[ℝ] Split ℝ G' :=
  (wordsEquiv e' neg').symm.toLinearMap ∘ₗ Ψ ∘ₗ (wordsEquiv e neg).toLinearMap

/-- The map on the words of the modules `G i` and the map `Ψ` correspond to each other under the
isomorphisms of the words. -/
theorem wordsEquiv_wordsConj (Ψ : GSym 𝓦.gr →ₗ[ℝ] GSym 𝓦'.gr) (z : Split ℝ G) :
    wordsEquiv e' neg' (wordsConj e neg e' neg' Ψ z) = Ψ (wordsEquiv e neg z) :=
  (wordsEquiv e' neg').apply_symm_apply _

/-- A map of degree zero between the words of `𝓦` and `𝓦'` which is compatible with the coalgebra
structures gives a morphism of the coalgebras of the modules. -/
theorem coalgebraMapLaw_wordsConj {Ψ : GSym 𝓦.gr →ₗ[ℝ] GSym 𝓦'.gr} (one : Ψ 1 = 1)
    (hε : ∀ c, GSym.counit 𝓦'.gr (Ψ c) = GSym.counit 𝓦.gr c)
    (hΨ : ∀ c, GSym.comul (Ψ c) = TensorProduct.map Ψ Ψ (GSym.comul c))
    (h₀ : IsHomog (GSym.gr 𝓦.gr) (GSym.gr 𝓦'.gr) 0 Ψ) :
    CoalgebraMapLaw (wordsConj e neg e' neg' Ψ) where
  map_one := (wordsEquiv e' neg').injective <| by
    rw [wordsEquiv_wordsConj, map_one (wordsEquiv e neg), one, map_one (wordsEquiv e' neg')]
  constantTerm_apply z := by
    rw [← counit_wordsEquiv e' neg', wordsEquiv_wordsConj, hε, counit_wordsEquiv]
  coproduct_apply z := by
    let φ := TensorProduct.map (wordsEquiv e' neg').toLinearMap (wordsEquiv e' neg').toLinearMap
    have hφ : Function.Injective φ :=
      (TensorProduct.congr (wordsEquiv e' neg').toLinearEquiv
        (wordsEquiv e' neg').toLinearEquiv).injective
    refine hφ ?_
    rw [← comul_wordsEquiv, wordsEquiv_wordsConj, hΨ, comul_wordsEquiv]
    refine LinearMap.congr_fun (f := TensorProduct.map Ψ Ψ ∘ₗ
      TensorProduct.map (wordsEquiv e neg).toLinearMap (wordsEquiv e neg).toLinearMap)
      (g := φ ∘ₗ TensorProduct.map (wordsConj e neg e' neg' Ψ) (wordsConj e neg e' neg' Ψ))
      (TensorProduct.ext' fun u v => ?_) (coproduct G z)
    simp only [φ, LinearMap.comp_apply, TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply,
      wordsEquiv_wordsConj]
  homogeneous {d z} hz := by
    rw [homogeneous_iff_wordsEquiv_mem e' neg', wordsEquiv_wordsConj, ← add_zero (-d)]
    exact h₀ _ _ (wordsEquiv_mem e neg hz)

/-- The part with values in the letters of a map of the words. -/
theorem suspension_cogeneratorProjection_wordsConj (Ψ : GSym 𝓦.gr →ₗ[ℝ] GSym 𝓦'.gr)
    (z : Split ℝ G) :
    suspension e' (cogeneratorProjection ℝ G' (wordsConj e neg e' neg' Ψ z)) =
      GSym.letter 𝓦'.gr (Ψ (wordsEquiv e neg z)) := by
  rw [← letter_wordsEquiv e' neg', wordsEquiv_wordsConj]

include neg' in
/-- A component of degree zero gives a map of degree zero on the words of `𝓦`. -/
theorem isHomog_suspendedMap {f : Split ℝ G →ₗ[ℝ] ⨁ i, G' i}
    (hf : ∀ {d : ℤ} {z : Split ℝ G}, Homogeneous ℝ G d z →
      Homogeneous ℝ G' d (linearPart ℝ G' (f z))) :
    IsHomog (GSym.gr 𝓦.gr) 𝓦'.gr 0 (suspendedMap e neg e' f) := fun n c hc => by
  have h₁ := wordsEquiv_mem e' neg' (hf (homogeneous_wordsEquiv_symm e neg hc))
  rw [wordsEquiv_linearPart] at h₁
  have h₂ := GSym.isHomog_letter _ _ h₁
  rwa [GSym.letter_ι, neg_neg] at h₂

/-- A component which is zero on the empty word gives a map which is zero on the empty word. -/
theorem suspendedMap_one {f : Split ℝ G →ₗ[ℝ] ⨁ i, G' i} (one : f 1 = 0) :
    suspendedMap e neg e' f 1 = 0 := by
  have h₁ := suspendedMap_wordsEquiv e neg e' f 1
  rwa [map_one (wordsEquiv e neg), one, map_zero] at h₁

/-- **A morphism between coalgebras of words is determined by its part with values in the letters.**
It is the coalgebra map `GSym.expo f` of `HolFol`, where `f` is this part. -/
theorem CoalgebraMapLaw.eq_wordsConj {Φ : Split ℝ G →ₗ[ℝ] Split ℝ G'} (h : CoalgebraMapLaw Φ) :
    wordsConj e neg e' neg'
      (GSym.expo (suspendedMap e neg e' (cogeneratorProjection ℝ G' ∘ₗ Φ))) = Φ := by
  let Ψ : GSym 𝓦.gr →ₗ[ℝ] GSym 𝓦'.gr := (wordsEquiv e' neg').toLinearMap ∘ₗ Φ ∘ₗ
    (wordsEquiv e neg).symm.toLinearMap
  have hΨ (z : Split ℝ G) : Ψ (wordsEquiv e neg z) = wordsEquiv e' neg' (Φ z) :=
    congrArg (fun z => wordsEquiv e' neg' (Φ z)) ((wordsEquiv e neg).symm_apply_apply z)
  have hl : GSym.letter 𝓦'.gr ∘ₗ Ψ =
      suspendedMap e neg e' (cogeneratorProjection ℝ G' ∘ₗ Φ) := LinearMap.ext fun c => by
    obtain ⟨z, rfl⟩ := (wordsEquiv e neg).surjective c
    rw [LinearMap.comp_apply, hΨ, letter_wordsEquiv, suspendedMap_wordsEquiv,
      LinearMap.comp_apply]
  have hE : GSym.expo (ℳ := 𝓦'.gr) (GSym.letter 𝓦'.gr ∘ₗ Ψ) = Ψ := by
    refine GSym.eq_expo_of_comul ?_ (fun c => ?_) fun c => ?_
    · have h₁ := hΨ 1
      rwa [_root_.map_one (wordsEquiv e neg), h.map_one,
        _root_.map_one (wordsEquiv e' neg')] at h₁
    · obtain ⟨z, rfl⟩ := (wordsEquiv e neg).surjective c
      rw [hΨ, counit_wordsEquiv, counit_wordsEquiv, h.constantTerm_apply]
    · obtain ⟨z, rfl⟩ := (wordsEquiv e neg).surjective c
      rw [hΨ, comul_wordsEquiv, comul_wordsEquiv, h.coproduct_apply]
      refine LinearMap.congr_fun (f := TensorProduct.map (wordsEquiv e' neg').toLinearMap
        (wordsEquiv e' neg').toLinearMap ∘ₗ TensorProduct.map Φ Φ)
        (g := TensorProduct.map Ψ Ψ ∘ₗ TensorProduct.map (wordsEquiv e neg).toLinearMap
          (wordsEquiv e neg).toLinearMap) (TensorProduct.ext' fun u v => ?_) (coproduct G z)
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, hΨ]
  refine LinearMap.ext fun z => (wordsEquiv e' neg').injective ?_
  rw [wordsEquiv_wordsConj, ← hl, hE, hΨ]

/-- A component of degree zero which is zero on the empty word gives a morphism of coalgebras. -/
theorem coalgebraMapLaw_wordsConj_expo {f : Split ℝ G →ₗ[ℝ] ⨁ i, G' i} (one : f 1 = 0)
    (hf : ∀ {d : ℤ} {z : Split ℝ G}, Homogeneous ℝ G d z →
      Homogeneous ℝ G' d (linearPart ℝ G' (f z))) :
    CoalgebraMapLaw (wordsConj e neg e' neg' (GSym.expo (suspendedMap e neg e' f))) := by
  have h₀ := isHomog_suspendedMap e neg e' neg' hf
  have h₁ := suspendedMap_one e neg e' one
  exact coalgebraMapLaw_wordsConj e neg e' neg' (GSym.expo_one h₁) (GSym.counit_expo h₀ h₁)
    (GSym.comul_expo h₀ h₁) (GSym.isHomog_expo h₀ h₁)

/-- The part with values in the letters of the morphism of coalgebras for a component `f` is `f`. -/
theorem cogeneratorProjection_wordsConj_expo {f : Split ℝ G →ₗ[ℝ] ⨁ i, G' i} (one : f 1 = 0)
    (hf : ∀ {d : ℤ} {z : Split ℝ G}, Homogeneous ℝ G d z →
      Homogeneous ℝ G' d (linearPart ℝ G' (f z))) (z : Split ℝ G) :
    cogeneratorProjection ℝ G'
      (wordsConj e neg e' neg' (GSym.expo (suspendedMap e neg e' f)) z) = f z := by
  refine suspension_injective e' ?_
  rw [suspension_cogeneratorProjection_wordsConj,
    GSym.letter_expo (isHomog_suspendedMap e neg e' neg' hf) (suspendedMap_one e neg e' one),
    suspendedMap_wordsEquiv]

end CoalgebraMap

section SumModule

variable (A : Type*) [CommRing A] [Algebra ℝ A] (G : ℕ → Type*) [∀ i, AddCommGroup (G i)]
  [∀ i, Module A (G i)] [∀ i, Module ℝ (G i)] [∀ i, IsScalarTower ℝ A (G i)]

/-- The sum of the modules `G i` as a graded module over `A`, where `G i` has the degree
`-(i + 1)`. -/
def sumModule : GrModule (Cdga.ofComm ℝ A) (⨁ i, G i) :=
  (DGModule.ofComplex (k := ℝ) (A := A) (P := G) (fun _ => 0) fun _ _ => rfl).toGrModule

/-- The module `G i` is the part of degree `-(i + 1)` of the sum. -/
def sumPart (i : ℕ) : G i ≃ₗ[A] (sumModule A G).baseGr (-(i + 1)) :=
  ofComplexPart (k := ℝ) (A := A) (P := G) (d := fun _ => 0) (fun _ _ => rfl) i

/-- The sum of the modules `G i` is zero in the degrees `n ≥ 0`. -/
theorem sumModule_gr_eq_bot (n : ℤ) (hn : 0 ≤ n) : (sumModule A G).gr n = ⊥ :=
  DGModule.ofComplex_gr_eq_bot (k := ℝ) (A := A) (P := G) (fun _ => 0) (fun _ _ => rfl) hn

end SumModule

section Lift

variable {G G' : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]
  [∀ i, AddCommGroup (G' i)] [∀ i, Module ℝ (G' i)]

/-- **The morphism of coalgebras with a given component.** Let `f` be a linear map on the words with
values in the sum of the modules `G' i` which has degree zero and is zero on the empty word. Then
`coalgebraLift f` is the morphism of coalgebras whose part with values in the letters is `f`. This
is the map `GSym.expo f` of the package `HolFol`, for the sums of the modules as graded modules. -/
def coalgebraLift (f : Split ℝ G →ₗ[ℝ] ⨁ i, G' i) : Split ℝ G →ₗ[ℝ] Split ℝ G' :=
  wordsConj (sumPart ℝ G) (sumModule_gr_eq_bot ℝ G) (sumPart ℝ G') (sumModule_gr_eq_bot ℝ G')
    (GSym.expo (suspendedMap (sumPart ℝ G) (sumModule_gr_eq_bot ℝ G) (sumPart ℝ G') f))

section

variable {f : Split ℝ G →ₗ[ℝ] ⨁ i, G' i} (one : f 1 = 0)
  (hf : ∀ {d : ℤ} {z : Split ℝ G}, Homogeneous ℝ G d z →
    Homogeneous ℝ G' d (linearPart ℝ G' (f z)))

include one hf in
/-- The map `coalgebraLift f` is a morphism of coalgebras. -/
theorem coalgebraMapLaw_coalgebraLift : CoalgebraMapLaw (coalgebraLift f) :=
  coalgebraMapLaw_wordsConj_expo _ _ _ _ one hf

include one hf in
/-- The part with values in the letters of `coalgebraLift f` is `f`. -/
theorem cogeneratorProjection_coalgebraLift (z : Split ℝ G) :
    cogeneratorProjection ℝ G' (coalgebraLift f z) = f z :=
  cogeneratorProjection_wordsConj_expo _ _ _ _ one hf z

end

/-- A morphism of coalgebras is the lift of its part with values in the letters. -/
theorem CoalgebraMapLaw.coalgebraLift_eq {Φ : Split ℝ G →ₗ[ℝ] Split ℝ G'}
    (h : CoalgebraMapLaw Φ) : coalgebraLift (cogeneratorProjection ℝ G' ∘ₗ Φ) = Φ :=
  h.eq_wordsConj _ _ _ _

/-- Two morphisms of coalgebras are equal if their parts with values in the letters are equal. -/
theorem CoalgebraMapLaw.ext {Φ Ψ : Split ℝ G →ₗ[ℝ] Split ℝ G'} (hΦ : CoalgebraMapLaw Φ)
    (hΨ : CoalgebraMapLaw Ψ)
    (h : ∀ z, cogeneratorProjection ℝ G' (Φ z) = cogeneratorProjection ℝ G' (Ψ z)) : Φ = Ψ := by
  have h' : cogeneratorProjection ℝ G' ∘ₗ Φ = cogeneratorProjection ℝ G' ∘ₗ Ψ := LinearMap.ext h
  rw [← hΦ.coalgebraLift_eq, h', hΨ.coalgebraLift_eq]

end Lift

/-! ### The morphism of coalgebras of a family of Taylor maps -/

section Family

variable {A : Type*} [CommRing A] [Algebra ℝ A]
  {G G' : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] [∀ i, Module ℝ (G i)]
  [∀ i, IsScalarTower ℝ A (G i)] [∀ i, AddCommGroup (G' i)] [∀ i, Module A (G' i)]
  [∀ i, Module ℝ (G' i)] [∀ i, IsScalarTower ℝ A (G' i)] {F : List (⨁ i, G i) → ⨁ i, G' i}

/-- **The Taylor maps of a map `Φ` of the words.** The suspension of the value on `[x_1, …, x_r]` is
`(-1) ^ (∑ (r - k) |x_k|) pr Φ (σ x_1 ⋯ σ x_r)`, where `pr` is the projection to the letters. -/
def taylorMapsOf (Φ : Split ℝ G →ₗ[ℝ] Split ℝ G') (w : List (⨁ i, G i)) : ⨁ i, G' i :=
  cogeneratorProjection ℝ G' (Φ (mixedWord ℝ G (decalageInputs G 0 w)))

/-- **The morphism of coalgebras of a family of Taylor maps.** It is determined by the property that
its Taylor maps are the maps `F_r` (`TaylorLaw.existsUnique_coalgebraMap`). -/
def TaylorLaw.coalgebraMap (h : TaylorLaw A F) : Split ℝ G →ₗ[ℝ] Split ℝ G' :=
  coalgebraLift h.component

/-- The morphism of a family of Taylor maps is a morphism of coalgebras. -/
theorem TaylorLaw.coalgebraMapLaw (h : TaylorLaw A F) : CoalgebraMapLaw h.coalgebraMap :=
  coalgebraMapLaw_coalgebraLift h.component_one h.component_degree

/-- The part with values in the letters of the morphism is the component of the family. -/
theorem TaylorLaw.cogeneratorProjection_coalgebraMap (h : TaylorLaw A F) (z : Split ℝ G) :
    cogeneratorProjection ℝ G' (h.coalgebraMap z) = h.component z :=
  cogeneratorProjection_coalgebraLift h.component_one h.component_degree z

/-- The part with values in the letters of the morphism on a word of homogeneous elements:
`pr Φ (σ x_1 ⋯ σ x_r) = (-1) ^ (∑ (r - k) |x_k|) σ F_r(x_1, …, x_r)`. -/
theorem TaylorLaw.cogeneratorProjection_coalgebraMap_wordValue (h : TaylorLaw A F)
    (w : List (Σ i, G i)) :
    cogeneratorProjection ℝ G' (h.coalgebraMap (wordValue ℝ w)) =
      koszul (decalage (slotDegrees w)) • F (slotInputs G w) := by
  rw [h.cogeneratorProjection_coalgebraMap, h.component_slots]

/-- The Taylor maps of the morphism are the given ones. -/
theorem TaylorLaw.taylorMapsOf_coalgebraMap (h : TaylorLaw A F) :
    taylorMapsOf h.coalgebraMap = F := funext fun w => by
  rw [taylorMapsOf, h.cogeneratorProjection_coalgebraMap, h.component_decalage]

/-- A morphism of coalgebras with the Taylor maps `F` is the morphism of the family `F`. -/
theorem TaylorLaw.eq_coalgebraMap (h : TaylorLaw A F) {Φ : Split ℝ G →ₗ[ℝ] Split ℝ G'}
    (hΦ : CoalgebraMapLaw Φ) (hF : taylorMapsOf Φ = F) : Φ = h.coalgebraMap := by
  refine hΦ.ext h.coalgebraMapLaw fun z => ?_
  rw [h.cogeneratorProjection_coalgebraMap]
  exact LinearMap.congr_fun (h.component_unique
    (f := cogeneratorProjection ℝ G' ∘ₗ Φ) fun w => congrFun hF w) z

/-- **A family of Taylor maps belongs to exactly one morphism of coalgebras.** For a family `F` with
the laws there is exactly one morphism of coalgebras with the Taylor maps `F`. In general the Taylor
maps of a morphism of coalgebras are linear only over `ℝ`. They satisfy the laws if and only if the
part of the morphism with values in the letters is linear over `A` in each letter
(`CoalgebraMapLaw.taylorLaw_iff`). -/
theorem TaylorLaw.existsUnique_coalgebraMap (h : TaylorLaw A F) :
    ∃! Φ : Split ℝ G →ₗ[ℝ] Split ℝ G', CoalgebraMapLaw Φ ∧ taylorMapsOf Φ = F :=
  ⟨h.coalgebraMap, ⟨h.coalgebraMapLaw, h.taylorMapsOf_coalgebraMap⟩,
    fun _ hΦ => h.eq_coalgebraMap hΦ.1 hΦ.2⟩

/-- **The laws of the Taylor maps of a morphism of coalgebras.** They hold if and only if the part
of the morphism with values in the letters is linear over `A` in each letter. So the families of
Taylor maps with the laws are the same as the morphisms of coalgebras with this property. -/
theorem CoalgebraMapLaw.taylorLaw_iff {Φ : Split ℝ G →ₗ[ℝ] Split ℝ G'} (h : CoalgebraMapLaw Φ) :
    TaylorLaw A (taylorMapsOf Φ) ↔ ∀ (z z' : Split ℝ G) (a : A) (x : ⨁ i, G i),
      cogeneratorProjection ℝ G' (Φ (z * (linearPart ℝ G (a • x) * z'))) =
        a • cogeneratorProjection ℝ G' (Φ (z * (linearPart ℝ G x * z'))) := by
  refine ⟨fun hF z z' a x => ?_, fun hs => ?_⟩
  · have h₁ := hF.component_mul_smul_mul a x z z'
    rwa [← hF.component_unique (f := cogeneratorProjection ℝ G' ∘ₗ Φ) fun _ => rfl] at h₁
  · refine TaylorLaw.of_component (f := cogeneratorProjection ℝ G' ∘ₗ Φ)
      (linearPart_injective ℝ G' ?_) (fun hz => ?_) hs
    · rw [LinearMap.comp_apply, h.map_one, linearPart_cogeneratorProjection, map_zero,
        ← wordValue_nil (G := G') ℝ, arityProjection_word]
      exact ite_eq_right zero_ne_one
    · rw [LinearMap.comp_apply, linearPart_cogeneratorProjection]
      exact arityProjection_homogeneous ℝ G' 1 (h.homogeneous hz)

end Family

end GlobalResolutions.Kernel.CE
