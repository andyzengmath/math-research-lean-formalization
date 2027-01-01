module

public import GlobalResolutions.HomologicalTaylorMaps
import HolFol.Components

/-!
# Morphisms of `L∞`-algebroids in homological degrees

Let `A` be a commutative algebra over `ℝ`. Let `s` and `s'` be `L∞`-algebroids over `A` in the sense
of the package `HolFol`, on graded modules `𝓦` and `𝓦'` which are zero in the degrees `n ≥ 0`. Their
parts of degree `-(i + 1)` are identified with modules `G i` and `G' i` for `i ≥ 0`. In homological
degrees `s` is given by its brackets `l_n` on the sum of the modules `G i` and by its anchor on
`G 0`. This file describes the `∞`-morphisms from `s` to `s'` in homological degrees.

An `∞`-morphism of `HolFol` is one linear map `F` from the words of `𝓦` to `𝓦'`. Its Taylor maps are
the maps `F_r` with `r` inputs in the sum of the modules `G i` and with values in the sum of the
modules `G' i`. For homogeneous elements `x_k` they are given by

`σ' F_r(x_1, …, x_r) = (-1) ^ (∑ (r - k) |x_k|) F (σ x_1 ⋯ σ x_r)`,

where `σ` and `σ'` are the suspensions. This is the sign of the décalage, which is also used for the
brackets: `σ l_r(x_1, …, x_r) = (-1) ^ (∑ (r - k) |x_k|) q (σ x_1 ⋯ σ x_r)`. All Taylor maps
together are one function `taylorMaps` on the lists.

We prove the following properties of the Taylor maps.

* They are linear over `A` in each input, they are graded antisymmetric, `F_r` has degree `r - 1`,
  and there is no Taylor map without inputs.
* The map `F_1` commutes with the differentials `∂` and `∂'` and with the anchors. It preserves the
  brackets `l_2` up to the homotopy `F_2`.
* All equations of an `∞`-morphism together say that the morphism of coalgebras of the family, from
  the words of the modules `G i` to the words of the modules `G' i`, intertwines the coderivations
  of the brackets.

The structure `AlgebroidHomLaw` consists of the laws of the first item, of the compatibility of
`F_1` with the anchors and of the equation for the coderivations. We show that these conditions
describe the `∞`-morphisms: every family `F_r` which satisfies them comes from exactly one
`∞`-morphism from `s` to `s'`. The composition of `∞`-morphisms corresponds to the composition of
the morphisms of coalgebras. Its first two Taylor maps are

`(F' F)_1(x) = F'_1(F_1 x)` and `(F' F)_2(x, y) = F'_1(F_2(x, y)) + F'_2(F_1 x, F_1 y)`.

The modules `𝓦` and `𝓦'` are not needed for the definition of the families with the laws. If only
the modules `G i` and `G' i` with their operations and anchors are given, then the sums of these
modules can be used for `𝓦` and `𝓦'` (`AlgebroidLaw.sumAlgebroid`, `AlgebroidHomLaw.sumHom`).

## Main definitions

* `taylorMaps e neg e' neg' F`: the Taylor maps of an `∞`-morphism `F`.
* `homologicalMap e neg e' neg' F`: the morphism of coalgebras of `F` on the words of the `G i`.
* `AlgebroidHomLaw h h' F`: the laws of an `∞`-morphism (Section 3.1 of the paper) between
  `L∞`-algebroids in the sense of Section 2.
* `algebroidHomEquiv`: the bijection between the `∞`-morphisms and the families with the laws.
* `AlgebroidLaw.sumAlgebroid`, `AlgebroidHomLaw.sumHom`: the `L∞`-algebroid of `HolFol` for
  operations with an anchor and the `∞`-morphism of `HolFol` for a family with the laws, without the
  choice of graded modules.
* `AlgebroidLaw.homEquiv`: the same bijection for the objects of the category of `HolFol` which are
  given by operations and an anchor.

## Main results

* `suspension_taylorMaps`: the formula for the Taylor maps.
* `taylorLaw_taylorMaps`: linearity, antisymmetry and degree.
* `taylorMaps_differential`, `partAnchor_taylorMaps`: the unary Taylor map is a chain map over the
  derivations of `A`.
* `taylorMaps_bracket_homotopy`: the equation in arity two.
* `homologicalMap_id`, `homologicalMap_comp`, `taylorMaps_comp_singleton`, `taylorMaps_comp_pair`:
  the identity and the composition.
* `taylorMaps_injective`: an `∞`-morphism is determined by its Taylor maps.
* `existsUnique_taylorMaps_eq`: a family with the laws comes from exactly one `∞`-morphism.
* `AlgebroidHomLaw.differential_apply`, `AlgebroidHomLaw.bracket_homotopy`: the equations in arity
  one and two for a family with the laws.
* `AlgebroidHomLaw.anchor_higher`: the anchor vanishes on the values of the Taylor maps with two or
  more inputs.
-/

@[expose] public section

open DirectSum HolFol
open GlobalResolutions.Kernel.Balanced
open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

/-! ### The Taylor maps of an `∞`-morphism -/

section Morphism

/-- The isomorphism of the words on a product of arbitrary elements. -/
theorem wordsEquiv_mixedWord {A W : Type*} [CommRing A] [Algebra ℝ A] [AddCommGroup W]
    [Module ℝ W] [Module A W] [IsScalarTower ℝ A W] {𝓦 : GrModule (Cdga.ofComm ℝ A) W}
    {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] [∀ i, Module ℝ (G i)]
    [∀ i, IsScalarTower ℝ A (G i)] (e : ∀ i : ℕ, G i ≃ₗ[A] 𝓦.baseGr (-(i + 1)))
    (neg : ∀ n, 0 ≤ n → 𝓦.gr n = ⊥) (w : List (⨁ i, G i)) :
    wordsEquiv e neg (mixedWord ℝ G w) = (w.map fun x => GSym.ι 𝓦.gr (suspension e x)).prod := by
  induction w with
  | nil => exact map_one (wordsEquiv e neg)
  | cons x w ih =>
    rw [mixedWord_cons, map_mul (wordsEquiv e neg), wordsEquiv_linearPart, ih, List.map_cons,
      List.prod_cons]

/-- The product of the letters of the suspensions of `n` elements is a word with `n` letters. -/
theorem prod_suspension_mem_ar {A W : Type*} [CommRing A] [Algebra ℝ A] [AddCommGroup W]
    [Module ℝ W] [Module A W] {𝓦 : GrModule (Cdga.ofComm ℝ A) W} {G : ℕ → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] (e : ∀ i : ℕ, G i ≃ₗ[A] 𝓦.baseGr (-(i + 1)))
    (w : List (⨁ i, G i)) :
    (w.map fun x => GSym.ι 𝓦.gr (suspension e x)).prod ∈ GSym.ar 𝓦.gr w.length := by
  induction w with
  | nil => exact GSym.one_mem_wt _
  | cons x w ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons]
    exact GSym.ι_mul_mem_ar_succ _ ih

/-- A linear map on the words of `𝓦` is zero on the words with `r` letters if and only if it is zero
on the products of the letters of `r` homogeneous elements of the modules `G i`. -/
theorem forall_mem_ar_iff {A W N : Type*} [CommRing A] [Algebra ℝ A] [AddCommGroup W]
    [Module ℝ W] [Module A W] [IsScalarTower ℝ A W] [AddCommGroup N] [Module ℝ N]
    {𝓦 : GrModule (Cdga.ofComm ℝ A) W} {G : ℕ → Type*} [∀ i, AddCommGroup (G i)]
    [∀ i, Module A (G i)] [∀ i, Module ℝ (G i)] [∀ i, IsScalarTower ℝ A (G i)]
    (e : ∀ i : ℕ, G i ≃ₗ[A] 𝓦.baseGr (-(i + 1))) (neg : ∀ n, 0 ≤ n → 𝓦.gr n = ⊥)
    (f : GSym 𝓦.gr →ₗ[ℝ] N) (r : ℕ) :
    (∀ c ∈ GSym.ar 𝓦.gr r, f c = 0) ↔
      ∀ w : List (Σ i, G i), w.length = r → f (wordsEquiv e neg (wordValue ℝ w)) = 0 := by
  refine ⟨fun h w hw => h _ ?_, fun h c hc => ?_⟩
  · have h₁ := prod_suspension_mem_ar e (slotInputs G w)
    rw [← wordsEquiv_mixedWord e neg, slotInputs, mixedWord_map_of, List.length_map, hw] at h₁
    exact h₁
  · have h₁ : GSym.ar 𝓦.gr r ≤ LinearMap.ker f := Submodule.span_le.2 fun c ⟨l, hl, hl'⟩ => by
      rcases eq_zero_or_exists_wordValue e neg hl with rfl | ⟨w, hw, rfl⟩
      · exact zero_mem _
      · exact h w (hw.trans (by simpa using hl'))
    exact h₁ hc

variable {A W W' W'' : Type*} [CommRing A] [Algebra ℝ A]
  [AddCommGroup W] [Module ℝ W] [Module A W] [IsScalarTower ℝ A W]
  {𝓦 : GrModule (Cdga.ofComm ℝ A) W}
  [AddCommGroup W'] [Module ℝ W'] [Module A W'] [IsScalarTower ℝ A W']
  {𝓦' : GrModule (Cdga.ofComm ℝ A) W'}
  [AddCommGroup W''] [Module ℝ W''] [Module A W''] [IsScalarTower ℝ A W'']
  {𝓦'' : GrModule (Cdga.ofComm ℝ A) W''}
  {G G' G'' : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] [∀ i, Module ℝ (G i)]
  [∀ i, IsScalarTower ℝ A (G i)] [∀ i, AddCommGroup (G' i)] [∀ i, Module A (G' i)]
  [∀ i, Module ℝ (G' i)] [∀ i, IsScalarTower ℝ A (G' i)] [∀ i, AddCommGroup (G'' i)]
  [∀ i, Module A (G'' i)] [∀ i, Module ℝ (G'' i)] [∀ i, IsScalarTower ℝ A (G'' i)]
  (e : ∀ i : ℕ, G i ≃ₗ[A] 𝓦.baseGr (-(i + 1))) (neg : ∀ n, 0 ≤ n → 𝓦.gr n = ⊥)
  (e' : ∀ i : ℕ, G' i ≃ₗ[A] 𝓦'.baseGr (-(i + 1))) (neg' : ∀ n, 0 ≤ n → 𝓦'.gr n = ⊥)
  (e'' : ∀ i : ℕ, G'' i ≃ₗ[A] 𝓦''.baseGr (-(i + 1))) (neg'' : ∀ n, 0 ≤ n → 𝓦''.gr n = ⊥)

section General

variable {s : PreLInfAlgebroid 𝓦} {s' : PreLInfAlgebroid 𝓦'} {s'' : PreLInfAlgebroid 𝓦''}

/-- **The morphism of coalgebras of an `∞`-morphism.** This is the coalgebra map of `F` between the
words of `𝓦` and `𝓦'`, written for the words of the modules `G i` and `G' i`. -/
def homologicalMap (F : LInfHom s s') : Split ℝ G →ₗ[ℝ] Split ℝ G' :=
  wordsConj e neg e' neg' (GSym.expo F.F)

/-- Under the isomorphisms of the words this map is the coalgebra map `GSym.expo F.F` of `F`. -/
theorem wordsEquiv_homologicalMap (F : LInfHom s s') (z : Split ℝ G) :
    wordsEquiv e' neg' (homologicalMap e neg e' neg' F z) =
      GSym.expo F.F (wordsEquiv e neg z) := wordsEquiv_wordsConj e neg e' neg' _ z

/-- The coalgebra map of an `∞`-morphism is a morphism of graded coalgebras. -/
theorem coalgebraMapLaw_homologicalMap (F : LInfHom s s') :
    CoalgebraMapLaw (homologicalMap e neg e' neg' F) :=
  coalgebraMapLaw_wordsConj e neg e' neg' (GSym.expo_one F.F_one)
    (GSym.counit_expo F.isHomog_F F.F_one) (GSym.comul_expo F.isHomog_F F.F_one)
    (GSym.isHomog_expo F.isHomog_F F.F_one)

/-- The part with values in the letters of the coalgebra map is the `∞`-morphism. -/
theorem suspension_homologicalMap (F : LInfHom s s') (z : Split ℝ G) :
    suspension e' (cogeneratorProjection ℝ G' (homologicalMap e neg e' neg' F z)) =
      F.F (wordsEquiv e neg z) := by
  rw [homologicalMap, suspension_cogeneratorProjection_wordsConj,
    GSym.letter_expo F.isHomog_F F.F_one]

/-- **The Taylor maps of an `∞`-morphism in homological degrees.** The value on a list of `r`
elements of the sum of the modules `G i` is the value of the Taylor map `F_r`. See
`suspension_taylorMaps` for the formula on homogeneous elements. -/
def taylorMaps (F : LInfHom s s') : List (⨁ i, G i) → ⨁ i, G' i :=
  taylorMapsOf (homologicalMap e neg e' neg' F)

/-- The Taylor maps on arbitrary elements. The signs of the décalage are applied to the inputs. -/
theorem suspension_taylorMaps_apply (F : LInfHom s s') (w : List (⨁ i, G i)) :
    suspension e' (taylorMaps e neg e' neg' F w) =
      F.F ((decalageInputs G 0 w).map fun x => GSym.ι 𝓦.gr (suspension e x)).prod := by
  rw [taylorMaps, taylorMapsOf, suspension_homologicalMap, wordsEquiv_mixedWord]

/-- **The formula for the Taylor maps.** For homogeneous elements `x_1, …, x_r` of the degrees
`d_1, …, d_r` this is `σ' F_r(x_1, …, x_r) = (-1) ^ (∑ (r - k) d_k) F (σ x_1 ⋯ σ x_r)`. -/
theorem suspension_taylorMaps (F : LInfHom s s') (w : List (Σ i, G i)) :
    suspension e' (taylorMaps e neg e' neg' F (slotInputs G w)) =
      koszul (decalage (slotDegrees w)) •
        F.F (w.map fun x => GSym.ι 𝓦.gr (gradedLetter e x.1 x.2)).prod := by
  rw [taylorMaps, taylorMapsOf, suspension_homologicalMap, mixedWord_decalageInputs,
    map_zsmul (wordsEquiv e neg), map_zsmul, wordsEquiv_wordValue]

/-- **The laws of the Taylor maps.** They are linear over `A` in each input and graded
antisymmetric, the Taylor map with `r` inputs has degree `r - 1`, and the value on the empty list is
zero. -/
theorem taylorLaw_taylorMaps (F : LInfHom s s') : TaylorLaw A (taylorMaps e neg e' neg' F) :=
  (coalgebraMapLaw_homologicalMap e neg e' neg' F).taylorLaw_iff.2 fun z z' a x =>
    suspension_injective e' <| by
      rw [map_smul (suspension e'), suspension_homologicalMap, suspension_homologicalMap,
        map_mul (wordsEquiv e neg), map_mul (wordsEquiv e neg), map_mul (wordsEquiv e neg),
        map_mul (wordsEquiv e neg), wordsEquiv_linearPart, wordsEquiv_linearPart,
        map_smul (suspension e), F.isLin_F.map_mul_smul_mul]

/-- The morphism of coalgebras which belongs to the family of the Taylor maps of `F` is the
coalgebra map of `F`. -/
theorem coalgebraMap_taylorMaps (F : LInfHom s s') :
    (taylorLaw_taylorMaps e neg e' neg' F).coalgebraMap = homologicalMap e neg e' neg' F :=
  ((taylorLaw_taylorMaps e neg e' neg' F).eq_coalgebraMap
    (coalgebraMapLaw_homologicalMap e neg e' neg' F) rfl).symm

/-- The unary Taylor map is the linear part of the `∞`-morphism. There is no sign. -/
theorem suspension_taylorMaps_singleton (F : LInfHom s s') (x : ⨁ i, G i) :
    suspension e' (taylorMaps e neg e' neg' F [x]) = F.linearPart (suspension e x) := by
  rw [suspension_taylorMaps_apply, decalageInputs, List.length_nil, Nat.add_zero, slotSign_zero,
    decalageInputs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rfl

/-- The binary Taylor map: `σ' F_2(x, y) = (-1) ^ |x| F (σ x σ y)`. -/
theorem suspension_taylorMaps_pair (F : LInfHom s s') (x y : ⨁ i, G i) :
    suspension e' (taylorMaps e neg e' neg' F [x, y]) =
      F.F (GSym.ι 𝓦.gr (suspension e (slotSign G 1 x)) * GSym.ι 𝓦.gr (suspension e y)) := by
  rw [suspension_taylorMaps_apply, decalageInputs, decalageInputs, decalageInputs,
    List.length_nil, List.length_singleton, Nat.add_zero, Nat.add_zero, slotSign_zero,
    List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil,
    mul_one]

/-- **An `∞`-morphism is determined by its Taylor maps.** -/
theorem taylorMaps_injective :
    Function.Injective (taylorMaps e neg e' neg' : LInfHom s s' → _) := fun F F' h => by
  refine LInfHom.ext (LinearMap.ext fun c => ?_)
  obtain ⟨z, rfl⟩ := (wordsEquiv e neg).surjective c
  refine LinearMap.congr_fun (f := F.F ∘ₗ (wordsEquiv e neg).toLinearMap)
    (g := F'.F ∘ₗ (wordsEquiv e neg).toLinearMap) (word_ext ℝ G W' fun w => ?_) z
  have h₁ := suspension_taylorMaps e neg e' neg' F w
  rw [h, suspension_taylorMaps, ← wordsEquiv_wordValue e neg] at h₁
  have h₂ := congrArg (koszul (decalage (slotDegrees w)) • ·) h₁
  simp only [smul_smul, koszul_sq, one_smul] at h₂
  exact h₂.symm

/-- The Taylor map with `r` inputs is zero if and only if the `∞`-morphism is zero on the words with
`r` letters. -/
theorem taylorMaps_eq_zero_iff (F : LInfHom s s') (r : ℕ) :
    (∀ w : List (⨁ i, G i), w.length = r → taylorMaps e neg e' neg' F w = 0) ↔
      ∀ c ∈ GSym.ar 𝓦.gr r, F.F c = 0 := by
  refine ⟨fun h => (forall_mem_ar_iff e neg F.F r).2 fun w hw => ?_, fun h w hw =>
    suspension_injective e' ?_⟩
  · have h₁ := suspension_taylorMaps e neg e' neg' F w
    rw [h (slotInputs G w) ((List.length_map _).trans hw), map_zero,
      ← wordsEquiv_wordValue e neg] at h₁
    have h₂ := congrArg (koszul (decalage (slotDegrees w)) • ·) h₁
    simp only [smul_smul, koszul_sq, one_smul, smul_zero] at h₂
    exact h₂.symm
  · have h₁ := prod_suspension_mem_ar e (decalageInputs G 0 w)
    rw [length_decalageInputs, hw] at h₁
    rw [suspension_taylorMaps_apply, h _ h₁, map_zero]

/-- The coalgebra map of the identity is the identity. -/
theorem homologicalMap_id (s : PreLInfAlgebroid 𝓦) :
    homologicalMap e neg e neg (LInfHom.id s) = LinearMap.id :=
  LinearMap.ext fun z => (wordsEquiv e neg).injective <| by
    rw [wordsEquiv_homologicalMap, LInfHom.expo_id, LinearMap.id_apply]

/-- **The composition.** The coalgebra map of a composition is the composition of the coalgebra
maps. -/
theorem homologicalMap_comp (F' : LInfHom s' s'') (F : LInfHom s s') :
    homologicalMap e neg e'' neg'' (F'.comp F) =
      homologicalMap e' neg' e'' neg'' F' ∘ₗ homologicalMap e neg e' neg' F :=
  LinearMap.ext fun z => (wordsEquiv e'' neg'').injective <| by
    rw [wordsEquiv_homologicalMap, LInfHom.expo_comp, LinearMap.comp_apply,
      wordsEquiv_homologicalMap, wordsEquiv_homologicalMap]

/-- The unary Taylor map of the identity is the identity. -/
theorem taylorMaps_id_singleton (s : PreLInfAlgebroid 𝓦) (x : ⨁ i, G i) :
    taylorMaps e neg e neg (LInfHom.id s) [x] = x :=
  suspension_injective e <| by
    rw [suspension_taylorMaps_singleton, LInfHom.linearPart_apply, LInfHom.id_F, GSym.letter_ι]

/-- The other Taylor maps of the identity are zero. -/
theorem taylorMaps_id_of_length_ne_one (s : PreLInfAlgebroid 𝓦) {w : List (⨁ i, G i)}
    (hw : w.length ≠ 1) : taylorMaps e neg e neg (LInfHom.id s) w = 0 :=
  suspension_injective e <| by
    rw [suspension_taylorMaps_apply, LInfHom.id_F, map_zero]
    match w with
    | [] => exact GSym.letter_one
    | [x] => exact absurd rfl hw
    | x :: y :: w =>
      simp only [decalageInputs, List.map_cons, List.prod_cons]
      rw [GSym.letter_ι_mul, GSym.counit_ι_mul, zero_smul]

/-- The unary Taylor map of a composition: `(F' F)_1(x) = F'_1(F_1 x)`. -/
theorem taylorMaps_comp_singleton (F' : LInfHom s' s'') (F : LInfHom s s') (x : ⨁ i, G i) :
    taylorMaps e neg e'' neg'' (F'.comp F) [x] =
      taylorMaps e' neg' e'' neg'' F' [taylorMaps e neg e' neg' F [x]] :=
  suspension_injective e'' <| by
    rw [suspension_taylorMaps_singleton, suspension_taylorMaps_singleton,
      suspension_taylorMaps_singleton, LInfHom.linearPart_apply, LInfHom.comp_F,
      GSym.expo_ι F.isHomog_F F.F_one]
    rfl

/-- The binary Taylor map of a composition:
`(F' F)_2(x, y) = F'_1(F_2(x, y)) + F'_2(F_1 x, F_1 y)`. -/
theorem taylorMaps_comp_pair (F' : LInfHom s' s'') (F : LInfHom s s') (x y : ⨁ i, G i) :
    taylorMaps e neg e'' neg'' (F'.comp F) [x, y] =
      taylorMaps e' neg' e'' neg'' F' [taylorMaps e neg e' neg' F [x, y]] +
        taylorMaps e' neg' e'' neg'' F'
          [taylorMaps e neg e' neg' F [x], taylorMaps e neg e' neg' F [y]] :=
  suspension_injective e'' <| by
    rw [map_add, suspension_taylorMaps_pair, suspension_taylorMaps_singleton,
      suspension_taylorMaps_pair, suspension_taylorMaps_pair,
      ← (taylorLaw_taylorMaps e neg e' neg' F).apply_slotSign, suspension_taylorMaps_singleton,
      suspension_taylorMaps_singleton, LInfHom.comp_F, GSym.expo_ι_mul_ι F.isHomog_F F.F_one,
      map_add]
    rfl

end General

/-! ### The equations of an `∞`-morphism -/

section Equations

variable {s : LInfAlgebroid 𝓦} {s' : LInfAlgebroid 𝓦'}

/-- The brackets on arbitrary elements. The signs of the décalage are applied to the inputs. -/
theorem suspension_homologicalBrackets_apply (s : LInfAlgebroid 𝓦) (w : List (⨁ i, G i)) :
    suspension e (homologicalBrackets e neg s w) =
      s.q ((decalageInputs G 0 w).map fun x => GSym.ι 𝓦.gr (suspension e x)).prod := by
  change suspension e (cogeneratorProjection ℝ G (bracketCoderivation e neg s
    (mixedWord ℝ G (decalageInputs G 0 w)))) = _
  rw [← letter_wordsEquiv e neg, wordsEquiv_bracketCoderivation, GSym.letter_coder,
    wordsEquiv_mixedWord]

/-- The binary bracket: `σ l_2(x, y) = (-1) ^ |x| q (σ x σ y)`. -/
theorem suspension_homologicalBrackets_pair (s : LInfAlgebroid 𝓦) (x y : ⨁ i, G i) :
    suspension e (homologicalBrackets e neg s [x, y]) =
      s.q (GSym.ι 𝓦.gr (suspension e (slotSign G 1 x)) * GSym.ι 𝓦.gr (suspension e y)) := by
  rw [suspension_homologicalBrackets_apply, decalageInputs, decalageInputs, decalageInputs,
    List.length_nil, List.length_singleton, Nat.add_zero, Nat.add_zero, slotSign_zero,
    List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil,
    mul_one]

/-- The anchor of `s` on the suspension of an element. -/
theorem anchor_suspension (s : LInfAlgebroid 𝓦) (x : ⨁ i, G i) :
    s.anchor (suspension e x) = partAnchor e s (x 0) := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, DirectSum.zero_apply, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, DirectSum.add_apply, map_add]
  | of i x =>
    rw [suspension_of]
    rcases eq_or_ne i 0 with rfl | hi
    · rw [DirectSum.of_eq_same, partAnchor_apply]
    · rw [DirectSum.of_eq_of_ne _ _ _ hi.symm, map_zero,
        s.anchor_eq_zero_of_ne (by omega) (gradedLetter_mem e i x)]

/-- **The equations of an `∞`-morphism.** The coalgebra map intertwines the coderivations of the
brackets. -/
theorem homologicalMap_bracketCoderivation
    (F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid) (z : Split ℝ G) :
    bracketCoderivation e' neg' s' (homologicalMap e neg e' neg' F z) =
      homologicalMap e neg e' neg' F (bracketCoderivation e neg s z) :=
  (wordsEquiv e' neg').injective <| by
    rw [wordsEquiv_bracketCoderivation, wordsEquiv_homologicalMap, wordsEquiv_homologicalMap,
      wordsEquiv_bracketCoderivation, F.coder_expo]

/-- **The equation in arity one.** The unary Taylor map is a chain map: `∂' (F_1 x) = F_1 (∂ x)`. -/
theorem taylorMaps_differential (F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid)
    (x : ⨁ i, G i) :
    (bracketLaw_homologicalBrackets e' neg' s').differential (taylorMaps e neg e' neg' F [x]) =
      taylorMaps e neg e' neg' F [(bracketLaw_homologicalBrackets e neg s).differential x] :=
  suspension_injective e' <| by
    have h := F.map_q (GSym.ι 𝓦.gr (suspension e x))
    rw [GSym.expo_ι F.isHomog_F F.F_one, GSym.coder_ι s.isHomog_q s.q_one] at h
    rw [suspension_differential, suspension_taylorMaps_singleton,
      suspension_taylorMaps_singleton, suspension_differential, map_neg,
      LInfHom.linearPart_apply, LInfHom.linearPart_apply, h]

/-- The unary Taylor map is compatible with the anchors: `ρ' (F_1 x) = ρ x`. The anchors only see
the components in `G' 0` and `G 0`. -/
theorem partAnchor_taylorMaps (F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid)
    (x : ⨁ i, G i) :
    partAnchor e' s' (taylorMaps e neg e' neg' F [x] 0) = partAnchor e s (x 0) := by
  rw [← anchor_suspension e', suspension_taylorMaps_singleton, F.anchor_linearPart,
    anchor_suspension e]

/-- **The equation in arity two.** The unary Taylor map preserves the binary bracket up to the
homotopy `F_2`. For `x` of degree `i` the equation is

`l'_2(F_1 x, F_1 y) - F_1(l_2(x, y)) = ∂' F_2(x, y) + F_2(∂ x, y) + (-1) ^ i F_2(x, ∂ y)`. -/
theorem taylorMaps_bracket_homotopy (F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid)
    (i : ℕ) (x : G i) (y : ⨁ i, G i) :
    homologicalBrackets e' neg' s' [taylorMaps e neg e' neg' F [DirectSum.of G i x],
        taylorMaps e neg e' neg' F [y]] -
      taylorMaps e neg e' neg' F [homologicalBrackets e neg s [DirectSum.of G i x, y]] =
    (bracketLaw_homologicalBrackets e' neg' s').differential
        (taylorMaps e neg e' neg' F [DirectSum.of G i x, y]) +
      taylorMaps e neg e' neg' F
        [(bracketLaw_homologicalBrackets e neg s).differential (DirectSum.of G i x), y] +
      koszul i • taylorMaps e neg e' neg' F [DirectSum.of G i x,
        (bracketLaw_homologicalBrackets e neg s).differential y] := by
  have hT := taylorLaw_taylorMaps e neg e' neg' F
  have hB := bracketLaw_homologicalBrackets e neg s
  have hB' := bracketLaw_homologicalBrackets e' neg' s'
  have add_right (u v w : ⨁ i, G i) : taylorMaps e neg e' neg' F [u, v + w] =
      taylorMaps e neg e' neg' F [u, v] + taylorMaps e neg e' neg' F [u, w] := hT.add [u] [] v w
  have add_one (v w : ⨁ i, G i) : taylorMaps e neg e' neg' F [v + w] =
      taylorMaps e neg e' neg' F [v] + taylorMaps e neg e' neg' F [w] := hT.add [] [] v w
  induction y using DirectSum.induction_on with
  | zero =>
    have h₁ : taylorMaps e neg e' neg' F [0] = 0 := by simpa using add_one 0 0
    have h₂ (u : ⨁ i, G i) : taylorMaps e neg e' neg' F [u, 0] = 0 := by
      simpa using add_right u 0 0
    have h₃ (u : ⨁ i, G i) : homologicalBrackets e neg s [u, 0] = 0 := hB.zero [u] []
    have h₄ (u : ⨁ i, G' i) : homologicalBrackets e' neg' s' [u, 0] = 0 := hB'.zero [u] []
    rw [h₁, h₄, h₃, h₁, h₂, h₂, map_zero, map_zero, h₂, smul_zero, sub_zero, add_zero, add_zero]
  | add y z hy hz =>
    have h₃ (u : ⨁ i, G i) : homologicalBrackets e neg s [u, y + z] =
      homologicalBrackets e neg s [u, y] + homologicalBrackets e neg s [u, z] := hB.add [u] [] y z
    have h₄ (u v w : ⨁ i, G' i) : homologicalBrackets e' neg' s' [u, v + w] =
      homologicalBrackets e' neg' s' [u, v] + homologicalBrackets e' neg' s' [u, w] :=
        hB'.add [u] [] v w
    rw [add_one, h₄, h₃, add_one, add_sub_add_comm, hy, hz, add_right, add_right, map_add, map_add,
      add_right, smul_add]
    abel
  | of j y =>
    have hx := gradedLetter_mem e i x
    have hy := gradedLetter_mem e j y
    have hsx : suspension e (slotSign G 1 (DirectSum.of G i x)) =
        koszul i • gradedLetter e i x := by
      rw [slotSign_of, Nat.cast_one, one_mul, map_zsmul, suspension_of]
    have hdx : suspension e (slotSign G 1
        ((bracketLaw_homologicalBrackets e neg s).differential (DirectSum.of G i x))) =
          koszul i • s.q (GSym.ι 𝓦.gr (gradedLetter e i x)) := by
      rw [slotSign_of_support G 1 (i - 1) _ fun k hk =>
        (bracketLaw_homologicalBrackets e neg s).differential_slot i k x (by omega),
        map_zsmul, suspension_differential, suspension_of, Nat.cast_one, one_mul, koszul_sub_one,
        neg_smul_neg]
    have hdy : suspension e
        ((bracketLaw_homologicalBrackets e neg s).differential (DirectSum.of G j y)) =
          -s.q (GSym.ι 𝓦.gr (gradedLetter e j y)) := by
      rw [suspension_differential, suspension_of]
    have h := F.map_q₂ hx hy
    have hn : (-((i : ℤ) + 1)).negOnePow • F.F (GSym.ι 𝓦.gr (gradedLetter e i x) *
        GSym.ι 𝓦.gr (s.q (GSym.ι 𝓦.gr (gradedLetter e j y)))) =
          -(koszul i • F.F (GSym.ι 𝓦.gr (gradedLetter e i x) *
            GSym.ι 𝓦.gr (s.q (GSym.ι 𝓦.gr (gradedLetter e j y))))) := by
      rw [negOnePow_smul_eq_koszul_smul, koszul_neg, koszul_add_one, neg_smul]
    rw [hn] at h
    refine suspension_injective e' ?_
    rw [map_sub, map_add, map_add, suspension_homologicalBrackets_pair, ← hT.apply_slotSign,
      suspension_taylorMaps_singleton, suspension_taylorMaps_singleton,
      suspension_taylorMaps_singleton, suspension_homologicalBrackets_pair, suspension_differential,
      suspension_taylorMaps_pair, suspension_taylorMaps_pair, map_zsmul (suspension e'),
      suspension_taylorMaps_pair, hsx, hdx, hdy, suspension_of]
    simp only [map_zsmul, smul_mul_assoc, map_neg, mul_neg, smul_neg, smul_smul, koszul_sq,
      one_smul, LInfHom.linearPart_apply]
    have h' := congrArg (koszul i • ·) (eq_sub_of_add_eq' h)
    simp only [smul_sub, smul_add, smul_neg, smul_smul, koszul_sq, one_smul] at h'
    rw [h']
    abel

end Equations

/-! ### The families which come from `∞`-morphisms -/

section Characterization

variable {l : List (⨁ i, G i) → ⨁ i, G i} {ρ : G 0 →ₗ[A] Derivation ℝ A A}
  {l' : List (⨁ i, G' i) → ⨁ i, G' i} {ρ' : G' 0 →ₗ[A] Derivation ℝ A A}
  {F : List (⨁ i, G i) → ⨁ i, G' i}

/-- **The laws of an `∞`-morphism between `L∞`-algebroids in the sense of Section 2.** The value of
`F` on a list of `r` elements is the value of the Taylor map `F_r`. By the structure `TaylorLaw` the
Taylor maps are linear over `A` in each input and graded antisymmetric, the Taylor map `F_r` has
degree `r - 1`, and the value on the empty list is zero.

The paper defines these `∞`-morphisms in Section 3.1 as morphisms of reduced dg coalgebras. It also
requires that the anchor vanishes on the values of `F_r` for `r ≥ 2`. This follows from the degrees,
because these values have positive degree and the anchor is defined on `G' 0`
(`AlgebroidHomLaw.anchor_higher`).

The field `coderivation_coalgebraMap` is the system of the equations between the Taylor maps and the
brackets in all arities. In arity one it says that `F_1` is a chain map
(`AlgebroidHomLaw.differential_apply`), and in arity two it is the equation
`AlgebroidHomLaw.bracket_homotopy`. -/
structure AlgebroidHomLaw (h : AlgebroidLaw l ρ) (h' : AlgebroidLaw l' ρ')
    (F : List (⨁ i, G i) → ⨁ i, G' i) : Prop extends TaylorLaw A F where
  /-- The morphism of coalgebras with the Taylor maps `F_r` intertwines the coderivations of the
  brackets `l_n` and `l'_n`. -/
  coderivation_coalgebraMap : ∀ z, h'.coderivation (toTaylorLaw.coalgebraMap z) =
    toTaylorLaw.coalgebraMap (h.coderivation z)
  /-- The unary Taylor map is compatible with the anchors. -/
  anchor : ∀ x : ⨁ i, G i, ρ' (F [x] 0) = ρ (x 0)

/-- The anchor vanishes on the values of the Taylor maps with at least two inputs. -/
theorem AlgebroidHomLaw.anchor_higher {h : AlgebroidLaw l ρ} {h' : AlgebroidLaw l' ρ'}
    (hF : AlgebroidHomLaw h h' F) (w : List (⨁ i, G i)) (hw : 2 ≤ w.length) :
    ρ' (F w 0) = 0 := by
  rw [hF.apply_zero w hw, map_zero]

/-- **The Taylor maps of an `∞`-morphism satisfy the laws.** -/
theorem algebroidHomLaw_taylorMaps {s : LInfAlgebroid 𝓦} {s' : LInfAlgebroid 𝓦'}
    (F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid) :
    AlgebroidHomLaw (algebroidLaw_homologicalBrackets e neg s)
      (algebroidLaw_homologicalBrackets e' neg' s') (taylorMaps e neg e' neg' F) where
  toTaylorLaw := taylorLaw_taylorMaps e neg e' neg' F
  coderivation_coalgebraMap z := by
    have h := coderivation_homologicalBrackets e neg s
    have h' := coderivation_homologicalBrackets e' neg' s'
    rw [coalgebraMap_taylorMaps]
    refine (LinearMap.congr_fun h' _).trans ?_
    rw [homologicalMap_bracketCoderivation]
    exact congrArg _ (LinearMap.congr_fun h z).symm
  anchor := partAnchor_taylorMaps e neg e' neg' F

/-- The morphism of coalgebras of a family of Taylor maps on the words of `𝓦`. -/
theorem TaylorLaw.wordsEquiv_coalgebraMap (h : TaylorLaw A F) (z : Split ℝ G) :
    wordsEquiv e' neg' (h.coalgebraMap z) =
      GSym.expo (suspendedMap e neg e' h.component) (wordsEquiv e neg z) := by
  have h₁ := h.coalgebraMapLaw.eq_wordsConj e neg e' neg'
  have h₂ : cogeneratorProjection ℝ G' ∘ₗ h.coalgebraMap = h.component :=
    LinearMap.ext h.cogeneratorProjection_coalgebraMap
  rw [h₂] at h₁
  conv_lhs => rw [← h₁]
  exact wordsEquiv_wordsConj e neg e' neg' _ z

/-- The component of a family of Taylor maps is multilinear over `A` on the words of `𝓦`. -/
theorem TaylorLaw.isLin_suspendedMap (h : TaylorLaw A F) :
    IsLin 𝓦 0 (suspendedMap e neg e' h.component) := fun i a _ x c => by
  obtain ⟨z, rfl⟩ := (wordsEquiv e neg).surjective c
  obtain ⟨v, rfl⟩ := (suspension_bijective e neg).2 x
  rw [zero_mul, Int.negOnePow_zero, one_smul, ← map_smul (suspension e),
    ← wordsEquiv_linearPart e neg, ← wordsEquiv_linearPart e neg, ← map_mul (wordsEquiv e neg),
    ← map_mul (wordsEquiv e neg), suspendedMap_wordsEquiv, suspendedMap_wordsEquiv,
    h.component_smul_mul, map_smul]

/-- On the words of `𝓦` the morphism of coalgebras of a family with the laws satisfies the
conditions of the package `HolFol` for an `∞`-morphism. -/
theorem AlgebroidHomLaw.symmetricMorphismLaw {s : LInfAlgebroid 𝓦} {s' : LInfAlgebroid 𝓦'}
    {h : AlgebroidLaw l ρ} {h' : AlgebroidLaw l' ρ'} (hF : AlgebroidHomLaw h h' F)
    (hs : homologicalBrackets e neg s = l) (hρ : partAnchor e s = ρ)
    (hs' : homologicalBrackets e' neg' s' = l') (hρ' : partAnchor e' s' = ρ') :
    SymmetricMorphismLaw s.toPreLInfAlgebroid s'.toPreLInfAlgebroid
      (GSym.expo (suspendedMap e neg e' hF.component)) := by
  subst hs hρ hs' hρ'
  have h₀ := isHomog_suspendedMap e neg e' neg' hF.component_degree
  have h₁ := suspendedMap_one e neg e' hF.component_one
  refine ⟨GSym.expo_one h₁, GSym.counit_expo h₀ h₁, GSym.comul_expo h₀ h₁,
    GSym.isHomog_expo h₀ h₁, fun c => ?_, ?_, fun x => ?_⟩
  · obtain ⟨z, rfl⟩ := (wordsEquiv e neg).surjective c
    have e₁ := coderivation_homologicalBrackets e neg s
    have e₂ := coderivation_homologicalBrackets e' neg' s'
    have e₃ := hF.coderivation_coalgebraMap z
    rw [← hF.wordsEquiv_coalgebraMap e neg e' neg', ← wordsEquiv_bracketCoderivation,
      ← wordsEquiv_bracketCoderivation, ← hF.wordsEquiv_coalgebraMap e neg e' neg', ← e₁, ← e₂]
    exact congrArg (wordsEquiv e' neg') e₃
  · have h₂ : GSym.letter 𝓦'.gr ∘ₗ GSym.expo (suspendedMap e neg e' hF.component) =
        suspendedMap e neg e' hF.component := LinearMap.ext (GSym.letter_expo h₀ h₁)
    rw [h₂]
    exact hF.isLin_suspendedMap e neg e'
  · obtain ⟨v, rfl⟩ := (suspension_bijective e neg).2 x
    rw [GSym.letter_expo h₀ h₁, ← wordsEquiv_linearPart e neg, suspendedMap_wordsEquiv,
      hF.component_linearPart, anchor_suspension, anchor_suspension, hF.anchor]

section Construction

variable {s : LInfAlgebroid 𝓦} {s' : LInfAlgebroid 𝓦'} {h : AlgebroidLaw l ρ}
  {h' : AlgebroidLaw l' ρ'} (hs : homologicalBrackets e neg s = l) (hρ : partAnchor e s = ρ)
  (hs' : homologicalBrackets e' neg' s' = l') (hρ' : partAnchor e' s' = ρ')

include hs hρ hs' hρ' in
/-- The Taylor maps of an `∞`-morphism satisfy the laws for the given operations. -/
theorem algebroidHomLaw_of_eq (Φ : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid) :
    AlgebroidHomLaw h h' (taylorMaps e neg e' neg' Φ) := by
  subst hs hρ hs' hρ'
  exact algebroidHomLaw_taylorMaps e neg e' neg' Φ

/-- **The `∞`-morphism which is given by a family of Taylor maps with the laws.** Here the
operations and the anchors of `s` and `s'` are the given ones. -/
def AlgebroidHomLaw.toLInfHom (hF : AlgebroidHomLaw h h' F) :
    LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid :=
  LInfHom.ofSymmetric neg (s'.strictAnchor_of_neg neg')
    (hF.symmetricMorphismLaw e neg e' neg' hs hρ hs' hρ')

/-- The coalgebra map of the constructed `∞`-morphism is the morphism of coalgebras of the given
family. -/
theorem AlgebroidHomLaw.homologicalMap_toLInfHom (hF : AlgebroidHomLaw h h' F) :
    homologicalMap e neg e' neg' (hF.toLInfHom e neg e' neg' hs hρ hs' hρ') =
      hF.coalgebraMap := by
  refine LinearMap.ext fun z => (wordsEquiv e' neg').injective ?_
  rw [wordsEquiv_homologicalMap, hF.wordsEquiv_coalgebraMap e neg e' neg', toLInfHom,
    LInfHom.expo_ofSymmetric]

/-- The Taylor maps of the constructed `∞`-morphism are the given ones. -/
theorem AlgebroidHomLaw.taylorMaps_toLInfHom (hF : AlgebroidHomLaw h h' F) :
    taylorMaps e neg e' neg' (hF.toLInfHom e neg e' neg' hs hρ hs' hρ') = F := by
  rw [taylorMaps, hF.homologicalMap_toLInfHom, hF.taylorMapsOf_coalgebraMap]

include hs hρ hs' hρ' in
/-- **A family of Taylor maps with the laws comes from exactly one `∞`-morphism.** -/
theorem existsUnique_taylorMaps_eq (hF : AlgebroidHomLaw h h' F) :
    ∃! Φ : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid,
      taylorMaps e neg e' neg' Φ = F :=
  ⟨hF.toLInfHom e neg e' neg' hs hρ hs' hρ', hF.taylorMaps_toLInfHom e neg e' neg' hs hρ hs' hρ',
    fun _ hΦ => taylorMaps_injective e neg e' neg'
      (hΦ.trans (hF.taylorMaps_toLInfHom e neg e' neg' hs hρ hs' hρ').symm)⟩

/-- **The `∞`-morphisms from `s` to `s'` are the same as the families of Taylor maps with the
laws.** -/
def algebroidHomEquiv (h : AlgebroidLaw l ρ) (h' : AlgebroidLaw l' ρ') :
    LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid ≃
      {F : List (⨁ i, G i) → ⨁ i, G' i // AlgebroidHomLaw h h' F} where
  toFun Φ := ⟨taylorMaps e neg e' neg' Φ, algebroidHomLaw_of_eq e neg e' neg' hs hρ hs' hρ' Φ⟩
  invFun F := F.2.toLInfHom e neg e' neg' hs hρ hs' hρ'
  left_inv _ := taylorMaps_injective e neg e' neg'
    (AlgebroidHomLaw.taylorMaps_toLInfHom e neg e' neg' hs hρ hs' hρ' _)
  right_inv F := Subtype.ext (F.2.taylorMaps_toLInfHom e neg e' neg' hs hρ hs' hρ')

end Construction

/-! ### Families of Taylor maps without graded modules -/

variable {h : AlgebroidLaw l ρ} {h' : AlgebroidLaw l' ρ'}

/-- **The `L∞`-algebroid of `HolFol` for operations with an anchor, without the choice of a graded
module.** The graded module is the sum of the modules `G i`, where `G i` has the degree
`-(i + 1)`. -/
def AlgebroidLaw.sumAlgebroid (h : AlgebroidLaw l ρ) : LInfAlgebroid (sumModule A G) :=
  h.toLInfAlgebroid (sumPart A G) (sumModule_gr_eq_bot A G)

/-- The operations of the `L∞`-algebroid on the sum of the modules are the given ones. -/
theorem AlgebroidLaw.homologicalBrackets_sumAlgebroid (h : AlgebroidLaw l ρ) :
    homologicalBrackets (sumPart A G) (sumModule_gr_eq_bot A G) h.sumAlgebroid = l :=
  h.homologicalBrackets_toLInfAlgebroid _ _

/-- The anchor of the `L∞`-algebroid on the sum of the modules is the given one. -/
theorem AlgebroidLaw.partAnchor_sumAlgebroid (h : AlgebroidLaw l ρ) :
    partAnchor (sumPart A G) h.sumAlgebroid = ρ :=
  h.partAnchor_toLInfAlgebroid _ _

/-- The differential of operations only depends on the operations. -/
private theorem BracketLaw.differential_congr {l₁ l₂ : List (⨁ i, G i) → ⨁ i, G i}
    (h₁ : BracketLaw G l₁) (h₂ : BracketLaw G l₂) (hl : l₁ = l₂) :
    h₁.differential = h₂.differential := by
  subst hl
  rfl

/-- The Taylor maps of an `∞`-morphism between the `L∞`-algebroids on the sums of the modules
satisfy the laws. -/
theorem algebroidHomLaw_taylorMaps_sumAlgebroid
    (Φ : LInfHom h.sumAlgebroid.toPreLInfAlgebroid h'.sumAlgebroid.toPreLInfAlgebroid) :
    AlgebroidHomLaw h h' (taylorMaps (sumPart A G) (sumModule_gr_eq_bot A G) (sumPart A G')
      (sumModule_gr_eq_bot A G') Φ) :=
  algebroidHomLaw_of_eq (sumPart A G) (sumModule_gr_eq_bot A G) (sumPart A G')
    (sumModule_gr_eq_bot A G') h.homologicalBrackets_sumAlgebroid h.partAnchor_sumAlgebroid
    h'.homologicalBrackets_sumAlgebroid h'.partAnchor_sumAlgebroid Φ

namespace AlgebroidHomLaw

/-- **The `∞`-morphism of `HolFol` for a family of Taylor maps with the laws, without the choice of
graded modules.** -/
def sumHom (hF : AlgebroidHomLaw h h' F) :
    LInfHom h.sumAlgebroid.toPreLInfAlgebroid h'.sumAlgebroid.toPreLInfAlgebroid :=
  hF.toLInfHom (sumPart A G) (sumModule_gr_eq_bot A G) (sumPart A G') (sumModule_gr_eq_bot A G')
    h.homologicalBrackets_sumAlgebroid h.partAnchor_sumAlgebroid
    h'.homologicalBrackets_sumAlgebroid h'.partAnchor_sumAlgebroid

/-- The coalgebra map of this `∞`-morphism is the morphism of coalgebras of the family. -/
theorem homologicalMap_sumHom (hF : AlgebroidHomLaw h h' F) :
    homologicalMap (sumPart A G) (sumModule_gr_eq_bot A G) (sumPart A G')
      (sumModule_gr_eq_bot A G') hF.sumHom = hF.coalgebraMap :=
  hF.homologicalMap_toLInfHom _ _ _ _ _ _ _ _

/-- The Taylor maps of this `∞`-morphism are the given ones. -/
theorem taylorMaps_sumHom (hF : AlgebroidHomLaw h h' F) :
    taylorMaps (sumPart A G) (sumModule_gr_eq_bot A G) (sumPart A G')
      (sumModule_gr_eq_bot A G') hF.sumHom = F :=
  hF.taylorMaps_toLInfHom _ _ _ _ _ _ _ _

/-- The equation in arity one for a family of Taylor maps with the laws. The unary Taylor map is a
chain map: `∂' (F_1 x) = F_1 (∂ x)`. -/
theorem differential_apply (hF : AlgebroidHomLaw h h' F) (x : ⨁ i, G i) :
    h'.differential (F [x]) = F [h.differential x] := by
  have h₁ := taylorMaps_differential (sumPart A G) (sumModule_gr_eq_bot A G) (sumPart A G')
    (sumModule_gr_eq_bot A G') hF.sumHom x
  rwa [hF.taylorMaps_sumHom, BracketLaw.differential_congr _ h.toBracketLaw
    h.homologicalBrackets_sumAlgebroid, BracketLaw.differential_congr _ h'.toBracketLaw
    h'.homologicalBrackets_sumAlgebroid] at h₁

/-- The equation in arity two for a family of Taylor maps with the laws. For `x` of degree `i` it is

`l'_2(F_1 x, F_1 y) - F_1(l_2(x, y)) = ∂' F_2(x, y) + F_2(∂ x, y) + (-1) ^ i F_2(x, ∂ y)`. -/
theorem bracket_homotopy (hF : AlgebroidHomLaw h h' F) (i : ℕ) (x : G i) (y : ⨁ i, G i) :
    l' [F [DirectSum.of G i x], F [y]] - F [l [DirectSum.of G i x, y]] =
      h'.differential (F [DirectSum.of G i x, y]) +
        F [h.differential (DirectSum.of G i x), y] +
          koszul i • F [DirectSum.of G i x, h.differential y] := by
  have h₁ := taylorMaps_bracket_homotopy (sumPart A G) (sumModule_gr_eq_bot A G) (sumPart A G')
    (sumModule_gr_eq_bot A G') hF.sumHom i x y
  rwa [hF.taylorMaps_sumHom, BracketLaw.differential_congr _ h.toBracketLaw
    h.homologicalBrackets_sumAlgebroid, BracketLaw.differential_congr _ h'.toBracketLaw
    h'.homologicalBrackets_sumAlgebroid, h.homologicalBrackets_sumAlgebroid,
    h'.homologicalBrackets_sumAlgebroid] at h₁

end AlgebroidHomLaw

end Characterization

end Morphism

/-! ### Morphisms in the category of `HolFol` -/

section Category

open CategoryTheory

variable {A : Type} [CommRing A] [Algebra ℝ A]
  {G G' : ℕ → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] [∀ i, Module ℝ (G i)]
  [∀ i, IsScalarTower ℝ A (G i)] [∀ i, AddCommGroup (G' i)] [∀ i, Module A (G' i)]
  [∀ i, Module ℝ (G' i)] [∀ i, IsScalarTower ℝ A (G' i)]
  {l : List (⨁ i, G i) → ⨁ i, G i} {ρ : G 0 →ₗ[A] Derivation ℝ A A}
  {l' : List (⨁ i, G' i) → ⨁ i, G' i} {ρ' : G' 0 →ₗ[A] Derivation ℝ A A}

/-- **The morphisms between the objects of the category of `HolFol` which are given by operations
and an anchor.** They are the same as the families of Taylor maps with the laws. -/
def AlgebroidLaw.homEquiv (h : AlgebroidLaw l ρ) (h' : AlgebroidLaw l' ρ') :
    (h.toLInfAlgebroidCat ⟶ h'.toLInfAlgebroidCat) ≃
      {F : List (⨁ i, G i) → ⨁ i, G' i // AlgebroidHomLaw h h' F} :=
  algebroidHomEquiv h.part h.toLInfAlgebroidCat_gr_eq_bot h'.part h'.toLInfAlgebroidCat_gr_eq_bot
    h.homologicalBrackets_toLInfAlgebroidCat h.partAnchor_toLInfAlgebroidCat
    h'.homologicalBrackets_toLInfAlgebroidCat h'.partAnchor_toLInfAlgebroidCat h h'

end Category

end GlobalResolutions.Kernel.CE
