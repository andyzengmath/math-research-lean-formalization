module

public import GlobalResolutions.HomologicalMorphisms
public import HolFol.StrictMorphisms

/-!
# Strict morphisms in homological degrees

Let `A` be a commutative algebra over `ℝ`. Let `G i` and `G' i` for `i ≥ 0` be modules over `A` with
brackets and anchors which are `L∞`-algebroids over `A` in the sense of Section 2 of the paper. In
that section a strict morphism is an `A`-linear chain map over the derivations of `A` which
preserves all brackets. So it consists of `A`-linear maps `f i` from `G i` to `G' i` with

`f (l_n(x_1, …, x_n)) = l'_n(f x_1, …, f x_n)` and `ρ' (f x) = ρ x`,

see `StrictHomLaw`. For `n = 1` the first equation says that `f` is a chain map, because the
differentials are `∂ = -l_1` and `∂' = -l'_1`.

In this file we compare the strict morphisms with the `∞`-morphisms.

* A strict morphism `f` has the Taylor maps `F_1 = f` and `F_r = 0` for `r ≠ 1`. This family
  satisfies the laws of an `∞`-morphism. Conversely, if an `∞`-morphism has the property that
  `F_r = 0` for `r ≥ 2`, then `F_1` is a strict morphism. So the strict morphisms are the same as
  the `∞`-morphisms whose Taylor maps with two or more inputs are zero.
* These `∞`-morphisms correspond to the strict morphisms of the package `HolFol`, which are defined
  by `A`-linear maps between the suspensions.

Hence the word *strict* has the same meaning in Section 2 of the paper, in `HolFol` and in the lemma
on the signed transport, where it says that the Taylor maps with two or more inputs are zero.

## Main definitions

* `StrictHomLaw l ρ l' ρ' f`: the maps `f i` are a strict morphism in the sense of Section 2.
* `strictFamily f`: the family of Taylor maps of a strict morphism.
* `suspendedLinearMap e neg e' f`: the map between the suspensions.

## Main results

* `strictHomLawEquiv`: the strict morphisms are the same as the `∞`-morphisms whose Taylor maps with
  two or more inputs are zero.
* `taylorMaps_strict_iff`, `AlgebroidLaw.isStrict_iff`: an `∞`-morphism of `HolFol` is strict if and
  only if its Taylor maps with two or more inputs are zero.
* `StrictHomLaw.isStrictHom`: the suspension of a strict morphism is a strict morphism of `HolFol`.
-/

@[expose] public section

open CategoryTheory DirectSum HolFol
open GlobalResolutions.Kernel.Balanced
open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

/-! ### Strict families of Taylor maps -/

section Morphisms

variable {A W W' : Type*} [CommRing A] [Algebra ℝ A]
  [AddCommGroup W] [Module ℝ W] [Module A W] [IsScalarTower ℝ A W]
  {𝓦 : GrModule (Cdga.ofComm ℝ A) W}
  [AddCommGroup W'] [Module ℝ W'] [Module A W'] [IsScalarTower ℝ A W']
  {𝓦' : GrModule (Cdga.ofComm ℝ A) W'}
  {G G' : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] [∀ i, Module ℝ (G i)]
  [∀ i, IsScalarTower ℝ A (G i)] [∀ i, AddCommGroup (G' i)] [∀ i, Module A (G' i)]
  [∀ i, Module ℝ (G' i)] [∀ i, IsScalarTower ℝ A (G' i)]
  (e : ∀ i : ℕ, G i ≃ₗ[A] 𝓦.baseGr (-(i + 1))) (neg : ∀ n, 0 ≤ n → 𝓦.gr n = ⊥)
  (e' : ∀ i : ℕ, G' i ≃ₗ[A] 𝓦'.baseGr (-(i + 1))) (neg' : ∀ n, 0 ≤ n → 𝓦'.gr n = ⊥)

/-- **The Taylor maps with two or more inputs are zero if and only if the `∞`-morphism is strict.**
The condition on the right says that the values of `F` only depend on the part with one letter. By
`HolFol.LInfAlgebroidCat.isStrict_iff` this means in `HolFol` that `F` is strict. -/
theorem taylorMaps_strict_iff {s : PreLInfAlgebroid 𝓦} {s' : PreLInfAlgebroid 𝓦'}
    (F : LInfHom s s') :
    (∀ w : List (⨁ i, G i), 2 ≤ w.length → taylorMaps e neg e' neg' F w = 0) ↔
      ∀ c, F.F c = F.F (GSym.ι 𝓦.gr (GSym.letter 𝓦.gr c)) := by
  constructor
  · intro h c
    refine LinearMap.congr_fun (f := F.F) (g := F.F ∘ₗ GSym.ι 𝓦.gr ∘ₗ GSym.letter 𝓦.gr)
      (GSym.hom_ext_ar fun n c hc => ?_) c
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    rcases Nat.lt_trichotomy n 1 with hn | rfl | hn
    · obtain rfl : n = 0 := by omega
      rw [GSym.letter_eq_zero zero_ne_one hc, map_zero, map_zero, GSym.eq_counit_smul_one hc,
        map_smul, F.F_one, smul_zero]
    · rw [← eq_ι_letter_of_mem_ar_one hc]
    · rw [GSym.letter_eq_zero (by omega) hc, map_zero, map_zero]
      exact (taylorMaps_eq_zero_iff e neg e' neg' F n).1 (fun w hw => h w (by omega)) c hc
  · intro h w hw
    refine (taylorMaps_eq_zero_iff e neg e' neg' F w.length).2 (fun c hc => ?_) w rfl
    rw [h, GSym.letter_eq_zero (by omega) hc, map_zero, map_zero]

/-- The signs of the décalage commute with a map which commutes with the signs of one input. -/
private theorem map_decalageInputs {f : (⨁ i, G i) → ⨁ i, G' i}
    (hf : ∀ k x, f (slotSign G k x) = slotSign G' k (f x)) (r : ℕ) (w : List (⨁ i, G i)) :
    (decalageInputs G r w).map f = decalageInputs G' r (w.map f) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [decalageInputs, List.map_cons, List.map_cons, decalageInputs, ih, hf, List.length_map]

/-- **If the Taylor maps with two or more inputs are zero, then the unary Taylor map preserves all
brackets**: `F_1 (l_n(x_1, …, x_n)) = l'_n(F_1 x_1, …, F_1 x_n)`. -/
theorem taylorMaps_homologicalBrackets_of_strict {s : LInfAlgebroid 𝓦} {s' : LInfAlgebroid 𝓦'}
    (F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid)
    (hF : ∀ w : List (⨁ i, G i), 2 ≤ w.length → taylorMaps e neg e' neg' F w = 0)
    (w : List (⨁ i, G i)) :
    taylorMaps e neg e' neg' F [homologicalBrackets e neg s w] =
      homologicalBrackets e' neg' s' (w.map fun x => taylorMaps e neg e' neg' F [x]) := by
  have h := IsStrictHom.of_letter F (p := F.linearPart)
    ((taylorMaps_strict_iff e neg e' neg' F).1 hF)
  refine suspension_injective e' ?_
  rw [suspension_taylorMaps_singleton, suspension_homologicalBrackets_apply, h.map_q,
    suspension_homologicalBrackets_apply, ← map_decalageInputs
      (taylorLaw_taylorMaps e neg e' neg' F).apply_slotSign, map_list_prod, List.map_map,
    List.map_map]
  refine congrArg (fun w : List (GSym 𝓦'.gr) => s'.q w.prod)
    (List.map_congr_left fun x _ => ?_)
  rw [Function.comp_apply, Function.comp_apply, GSym.map_ι, suspension_taylorMaps_singleton]
  rfl

/-! ### Strict morphisms in the sense of Section 2 -/

variable {l : List (⨁ i, G i) → ⨁ i, G i} {ρ : G 0 →ₗ[A] Derivation ℝ A A}
  {l' : List (⨁ i, G' i) → ⨁ i, G' i} {ρ' : G' 0 →ₗ[A] Derivation ℝ A A}
  {F : List (⨁ i, G i) → ⨁ i, G' i} {f : ∀ i, G i →ₗ[A] G' i}

variable (l ρ l' ρ') in
/-- **A strict morphism in the sense of Section 2.** It consists of `A`-linear maps `f i` from `G i`
to `G' i`, and so it has degree zero. The map `DirectSum.lmap f` is their sum. The definition in the
paper also requires that `f` is a chain map. This is the equation `map_bracket` for lists of one
element, because `∂ = -l_1` and `∂' = -l'_1`. The anchors are zero in positive degrees, and so the
second equation is only needed in degree zero. -/
structure StrictHomLaw (f : ∀ i, G i →ₗ[A] G' i) : Prop where
  /-- The maps preserve all brackets: `f (l_n(x_1, …, x_n)) = l'_n(f x_1, …, f x_n)`. -/
  map_bracket : ∀ w : List (⨁ i, G i),
    DirectSum.lmap f (l w) = l' (w.map (DirectSum.lmap f))
  /-- The maps are compatible with the anchors: `ρ' (f x) = ρ x`. -/
  anchor : ∀ x : G 0, ρ' (f 0 x) = ρ x

omit [∀ i, IsScalarTower ℝ A (G i)] [∀ i, IsScalarTower ℝ A (G' i)] in
/-- A strict morphism is a chain map: `∂' (f x) = f (∂ x)`. -/
theorem StrictHomLaw.differential_lmap (hf : StrictHomLaw l ρ l' ρ' f) (h : BracketLaw G l)
    (h' : BracketLaw G' l') (x : ⨁ i, G i) :
    h'.differential (DirectSum.lmap f x) = DirectSum.lmap f (h.differential x) := by
  refine neg_injective ?_
  rw [← h'.unary, ← map_neg, ← h.unary, hf.map_bracket]
  rfl

/-- The family of Taylor maps of a strict morphism. The unary Taylor map is the sum of the maps
`f i`, and all other Taylor maps are zero. -/
def strictFamily (f : ∀ i, G i →ₗ[A] G' i) : List (⨁ i, G i) → ⨁ i, G' i
  | [x] => DirectSum.lmap f x
  | _ => 0

/-- **The suspension of a family of maps.** It is the `A`-linear map from `𝓦` to `𝓦'` which is given
on the part of degree `-(i + 1)` by the map `f i`. -/
def suspendedLinearMap (f : ∀ i, G i →ₗ[A] G' i) : W →ₗ[A] W' :=
  suspension e' ∘ₗ DirectSum.lmap f ∘ₗ (suspensionEquiv e neg).symm.toLinearMap

omit [IsScalarTower ℝ A W'] [∀ i, Module ℝ (G' i)] [∀ i, IsScalarTower ℝ A (G' i)] in
/-- The suspension of a family of maps on the suspension of an element: it is `σ' (f x)` on
`σ x`. -/
theorem suspendedLinearMap_suspension (f : ∀ i, G i →ₗ[A] G' i) (x : ⨁ i, G i) :
    suspendedLinearMap e neg e' f (suspension e x) = suspension e' (DirectSum.lmap f x) :=
  congrArg (fun x => suspension e' (DirectSum.lmap f x))
    ((suspensionEquiv e neg).symm_apply_apply x)

/-- The suspension of a family of maps on a homogeneous element. -/
theorem suspendedLinearMap_gradedLetter (f : ∀ i, G i →ₗ[A] G' i) (i : ℕ) (x : G i) :
    suspendedLinearMap e neg e' f (gradedLetter e i x) = gradedLetter e' i (f i x) := by
  rw [← suspension_of, suspendedLinearMap_suspension, DirectSum.lmap_of, suspension_of]

include neg neg' in
/-- **The suspension of a strict morphism is a strict morphism of `HolFol`.** Here `s` and `s'` are
the `L∞`-algebroids on `𝓦` and `𝓦'` with the given operations and anchors. -/
theorem StrictHomLaw.isStrictHom {s : LInfAlgebroid 𝓦} {s' : LInfAlgebroid 𝓦'}
    (hf : StrictHomLaw l ρ l' ρ' f)
    (hs : homologicalBrackets e neg s = l) (hρ : partAnchor e s = ρ)
    (hs' : homologicalBrackets e' neg' s' = l') (hρ' : partAnchor e' s' = ρ') :
    IsStrictHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid (suspendedLinearMap e neg e' f) := by
  have hm : ∀ i, ∀ x ∈ 𝓦.gr i,
      (suspendedLinearMap e neg e' f).restrictScalars ℝ x ∈ 𝓦'.gr i := fun i x hx => by
    rcases eq_zero_or_exists_gradedLetter e neg hx with rfl | ⟨j, rfl, y, rfl⟩
    · rw [map_zero]
      exact zero_mem _
    · rw [LinearMap.restrictScalars_apply, suspendedLinearMap_gradedLetter]
      exact gradedLetter_mem e' j _
  have hw (w : List (Σ i, G i)) :
      GSym.map ((suspendedLinearMap e neg e' f).restrictScalars ℝ) hm
        (w.map fun x => GSym.ι 𝓦.gr (gradedLetter e x.1 x.2)).prod =
          ((w.map fun x => (⟨x.1, f x.1 x.2⟩ : Σ i, G' i)).map
            fun x => GSym.ι 𝓦'.gr (gradedLetter e' x.1 x.2)).prod := by
    rw [map_list_prod, List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun x _ => ?_)
    rw [Function.comp_apply, Function.comp_apply, GSym.map_ι, LinearMap.restrictScalars_apply,
      suspendedLinearMap_gradedLetter]
  refine ⟨hm, fun c => ?_, fun a c => ?_⟩
  · obtain ⟨z, rfl⟩ := (wordsEquiv e neg).surjective c
    refine LinearMap.congr_fun
      (f := (suspendedLinearMap e neg e' f).restrictScalars ℝ ∘ₗ s.q ∘ₗ
        (wordsEquiv e neg).toLinearMap)
      (g := s'.q ∘ₗ
        (GSym.map ((suspendedLinearMap e neg e' f).restrictScalars ℝ) hm).toLinearMap ∘ₗ
          (wordsEquiv e neg).toLinearMap) (word_ext ℝ G W' fun w => ?_) z
    change suspendedLinearMap e neg e' f (s.q (wordsEquiv e neg (wordValue ℝ w))) =
      s'.q (GSym.map _ hm (wordsEquiv e neg (wordValue ℝ w)))
    have h₁ := suspension_homologicalBrackets e neg s w
    have h₂ := suspension_homologicalBrackets e' neg' s'
      (w.map fun x => (⟨x.1, f x.1 x.2⟩ : Σ i, G' i))
    have h₃ := hf.map_bracket (slotInputs G w)
    have h₄ : (slotInputs G w).map (DirectSum.lmap f) =
        slotInputs G' (w.map fun x => (⟨x.1, f x.1 x.2⟩ : Σ i, G' i)) := by
      rw [slotInputs, slotInputs, List.map_map, List.map_map]
      exact List.map_congr_left fun x _ => DirectSum.lmap_of f x.1 x.2
    have h₅ : slotDegrees (w.map fun x => (⟨x.1, f x.1 x.2⟩ : Σ i, G' i)) = slotDegrees w := by
      rw [slotDegrees, slotDegrees, List.map_map]
      rfl
    have h₆ := congrArg (fun y => koszul (decalage (slotDegrees w)) •
      suspendedLinearMap e neg e' f y) h₁
    rw [map_zsmul, smul_smul, koszul_sq, one_smul, suspendedLinearMap_suspension, hs, h₃, h₄, ← hs',
      h₂, h₅, smul_smul, koszul_sq, one_smul] at h₆
    rw [wordsEquiv_wordValue, hw, h₆]
  · obtain ⟨x, hx⟩ := (suspension_bijective e neg).2 (GSym.letter 𝓦.gr c)
    have h₁ : s'.anchor (suspendedLinearMap e neg e' f (GSym.letter 𝓦.gr c)) =
        s.anchor (GSym.letter 𝓦.gr c) := by
      rw [← hx, suspendedLinearMap_suspension, anchor_suspension, anchor_suspension, hρ, hρ',
        DirectSum.lmap_apply, hf.anchor]
    rw [(s.strictAnchor_of_neg neg).Q_apply,
      (s'.strictAnchor_of_neg neg').Q_apply a (GSym.map _ hm c), GSym.counit_map,
      GSym.letter_map, LinearMap.restrictScalars_apply,
      ← PreLInfAlgebroid.anchor_apply, ← PreLInfAlgebroid.anchor_apply, h₁]

/-- The Taylor maps of the `∞`-morphism of `HolFol` which is given by the suspension of the maps
`f i`. -/
theorem taylorMaps_toLInfHom_suspendedLinearMap {s : LInfAlgebroid 𝓦} {s' : LInfAlgebroid 𝓦'}
    (hp : IsStrictHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid (suspendedLinearMap e neg e' f)) :
    taylorMaps e neg e' neg' hp.toLInfHom = strictFamily f := funext fun w =>
  suspension_injective e' <| by
    have h₀ (c : GSym 𝓦.gr) : hp.toLInfHom.F c =
      suspendedLinearMap e neg e' f (GSym.letter 𝓦.gr c) := rfl
    match w with
    | [] =>
      rw [suspension_taylorMaps_apply, h₀, decalageInputs, List.map_nil, List.prod_nil,
        GSym.letter_one, map_zero]
      exact (map_zero _).symm
    | [x] =>
      rw [suspension_taylorMaps_singleton, LInfHom.linearPart_apply, h₀, GSym.letter_ι,
        suspendedLinearMap_suspension]
      rfl
    | x :: y :: w =>
      rw [suspension_taylorMaps_apply, h₀, decalageInputs, decalageInputs, List.map_cons,
        List.map_cons, List.prod_cons, List.prod_cons, GSym.letter_ι_mul, GSym.counit_ι_mul,
        zero_smul, map_zero]
      exact (map_zero _).symm

end Morphisms

/-! ### The strict morphisms among the `∞`-morphisms -/

section Families

variable {A : Type*} [CommRing A] [Algebra ℝ A] {G G' : ℕ → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] [∀ i, Module ℝ (G i)]
  [∀ i, IsScalarTower ℝ A (G i)] [∀ i, AddCommGroup (G' i)] [∀ i, Module A (G' i)]
  [∀ i, Module ℝ (G' i)] [∀ i, IsScalarTower ℝ A (G' i)]
  {l : List (⨁ i, G i) → ⨁ i, G i} {ρ : G 0 →ₗ[A] Derivation ℝ A A}
  {l' : List (⨁ i, G' i) → ⨁ i, G' i} {ρ' : G' 0 →ₗ[A] Derivation ℝ A A}
  {F : List (⨁ i, G i) → ⨁ i, G' i} {f : ∀ i, G i →ₗ[A] G' i}

/-- **A strict morphism is an `∞`-morphism.** Its family of Taylor maps satisfies the laws of an
`∞`-morphism. -/
theorem StrictHomLaw.algebroidHomLaw (hf : StrictHomLaw l ρ l' ρ' f) (h : AlgebroidLaw l ρ)
    (h' : AlgebroidLaw l' ρ') : AlgebroidHomLaw h h' (strictFamily f) := by
  have hp := hf.isStrictHom (sumPart A G) (sumModule_gr_eq_bot A G) (sumPart A G')
    (sumModule_gr_eq_bot A G') (s := h.sumAlgebroid) (s' := h'.sumAlgebroid)
    h.homologicalBrackets_sumAlgebroid h.partAnchor_sumAlgebroid
    h'.homologicalBrackets_sumAlgebroid h'.partAnchor_sumAlgebroid
  have h₁ := algebroidHomLaw_taylorMaps_sumAlgebroid (h := h) (h' := h') hp.toLInfHom
  rwa [taylorMaps_toLInfHom_suspendedLinearMap] at h₁

/-- The part of degree `i` of the unary Taylor map. It is an `A`-linear map from `G i` to `G' i`. -/
def TaylorLaw.unaryPart (hF : TaylorLaw A F) (i : ℕ) : G i →ₗ[A] G' i where
  toFun x := F [DirectSum.of G i x] i
  map_add' x y := by
    rw [map_add]
    exact congrArg (fun z : ⨁ i, G' i => z i) (hF.add [] [] _ _)
  map_smul' a x := by
    have hs : DirectSum.of G i (a • x) = a • DirectSum.of G i x :=
      (DirectSum.lof A ℕ G i).map_smul a x
    rw [hs]
    exact congrArg (fun z : ⨁ i, G' i => z i) (hF.smul [] [] a _)

/-- The unary Taylor map is the sum of its parts. -/
theorem TaylorLaw.lmap_unaryPart (hF : TaylorLaw A F) (x : ⨁ i, G i) :
    DirectSum.lmap hF.unaryPart x = F [x] := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, ← hF.component_linearPart, map_zero, map_zero]
  | add x y hx hy => rw [map_add, hx, hy]; exact (hF.add [] [] x y).symm
  | of i x =>
    rw [DirectSum.lmap_of]
    refine DFinsupp.ext fun j => ?_
    by_cases hj : j = i
    · subst hj
      exact DirectSum.of_eq_same _ _
    · refine (DirectSum.of_eq_of_ne _ _ _ hj).trans ?_
      exact (hF.slot [⟨i, x⟩] j (by simpa [slotDegrees] using hj)).symm

/-- **If the Taylor maps of an `∞`-morphism with two or more inputs are zero, then its unary Taylor
map is a strict morphism.** -/
theorem AlgebroidHomLaw.strictHomLaw {h : AlgebroidLaw l ρ} {h' : AlgebroidLaw l' ρ'}
    (hF : AlgebroidHomLaw h h' F) (hF' : ∀ w : List (⨁ i, G i), 2 ≤ w.length → F w = 0) :
    StrictHomLaw l ρ l' ρ' hF.unaryPart where
  map_bracket w := by
    have h₁ := taylorMaps_homologicalBrackets_of_strict (sumPart A G) (sumModule_gr_eq_bot A G)
      (sumPart A G') (sumModule_gr_eq_bot A G') hF.sumHom
      (by rwa [hF.taylorMaps_sumHom]) w
    rw [hF.taylorMaps_sumHom, h.homologicalBrackets_sumAlgebroid,
      h'.homologicalBrackets_sumAlgebroid] at h₁
    rw [hF.lmap_unaryPart, h₁]
    exact congrArg l' (List.map_congr_left fun x _ => (hF.lmap_unaryPart x).symm)
  anchor x := by
    have h₁ := hF.anchor (DirectSum.of G 0 x)
    rwa [DirectSum.of_eq_same] at h₁

/-- A family of Taylor maps which are zero on two or more inputs is the family of its unary Taylor
map. -/
theorem TaylorLaw.strictFamily_unaryPart (hF : TaylorLaw A F)
    (hF' : ∀ w : List (⨁ i, G i), 2 ≤ w.length → F w = 0) : strictFamily hF.unaryPart = F :=
  funext fun w => match w with
    | [] => hF.empty.symm
    | [x] => hF.lmap_unaryPart x
    | _ :: _ :: _ => (hF' _ (by simp)).symm

/-- **The strict morphisms in the sense of Section 2 are the `∞`-morphisms whose Taylor maps with
two or more inputs are zero.** A strict morphism is sent to the family which is given by the strict
morphism in arity one and by zero in the other arities. The inverse map sends a family to its unary
Taylor map. -/
def strictHomLawEquiv (h : AlgebroidLaw l ρ) (h' : AlgebroidLaw l' ρ') :
    {f : ∀ i, G i →ₗ[A] G' i // StrictHomLaw l ρ l' ρ' f} ≃
      {F : List (⨁ i, G i) → ⨁ i, G' i //
        AlgebroidHomLaw h h' F ∧ ∀ w : List (⨁ i, G i), 2 ≤ w.length → F w = 0} where
  toFun f := ⟨strictFamily f.1, f.2.algebroidHomLaw h h', fun w _ => match w with
    | _ :: _ :: _ => rfl⟩
  invFun F := ⟨F.2.1.unaryPart, F.2.1.strictHomLaw F.2.2⟩
  left_inv f := Subtype.ext <| funext fun i => LinearMap.ext fun x =>
    (congrArg (fun z : ⨁ i, G' i => z i) (DirectSum.lmap_of f.1 i x)).trans
      (DirectSum.of_eq_same _ _)
  right_inv F := Subtype.ext (F.2.1.strictFamily_unaryPart F.2.2)

end Families

/-! ### Strict morphisms in the category of `HolFol` -/

section Category

variable {A : Type} [CommRing A] [Algebra ℝ A] {G G' : ℕ → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] [∀ i, Module ℝ (G i)]
  [∀ i, IsScalarTower ℝ A (G i)] [∀ i, AddCommGroup (G' i)] [∀ i, Module A (G' i)]
  [∀ i, Module ℝ (G' i)] [∀ i, IsScalarTower ℝ A (G' i)]
  {l : List (⨁ i, G i) → ⨁ i, G i} {ρ : G 0 →ₗ[A] Derivation ℝ A A}
  {l' : List (⨁ i, G' i) → ⨁ i, G' i} {ρ' : G' 0 →ₗ[A] Derivation ℝ A A}

/-- **Strictness in the category of `HolFol`.** A morphism between the objects which are given by
operations with an anchor is strict in the sense of `HolFol` if and only if its Taylor maps with two
or more inputs are zero. By `strictHomLawEquiv` this means that it is a strict morphism in the sense
of Section 2. -/
theorem AlgebroidLaw.isStrict_iff (h : AlgebroidLaw l ρ) (h' : AlgebroidLaw l' ρ')
    (f : h.toLInfAlgebroidCat ⟶ h'.toLInfAlgebroidCat) :
    LInfAlgebroidCat.IsStrict f ↔
      ∀ w : List (⨁ i, G i), 2 ≤ w.length → (h.homEquiv h' f).1 w = 0 :=
  LInfAlgebroidCat.isStrict_iff.trans (taylorMaps_strict_iff _ _ _ _ _).symm

end Category

end GlobalResolutions.Kernel.CE
