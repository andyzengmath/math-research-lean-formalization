module

public import GlobalResolutions.CochainSplit
public import GlobalResolutions.CEAnchorOperator
import GlobalResolutions.CEAnchorFunctions

/-!
# The brackets and the differential in homological degrees

Let `E` be an `L∞`-algebroid over `M` whose homogeneous parts `E_i` lie in the degrees `i ≥ 0`.
There are two notations for its brackets.

* In the paper the brackets `l_n` are operations on the sections of `E`. They are graded
  antisymmetric and have the degree `n - 2`, and `l_1 = -∂`, where `∂ : E_i → E_{i - 1}` is the
  differential of the complex.
* The package `HolFol` uses the suspension `E[1]` in cohomological degrees. All brackets together
  are one map `s.q` from the words of the module of `E[1]` to this module.

The two notations are related by the formula
`σ l_n(x_1, …, x_n) = (-1) ^ (∑ (n - k) |x_k|) q (σ x_1 ⋯ σ x_n)`, where `σ : E → E[1]` is the
suspension. In the paper the suspension is denoted by `s`.

In this file an `L∞`-algebroid `s` of the package `HolFol` is translated to the notation of the
paper. We show that the operations `l_n` with the anchor are an `L∞`-algebroid in the sense of
Section 2 of the paper: they satisfy the Jacobi identities, the anchor is compatible with `∂` and
with `l_2`, and the Leibniz rules hold. For `n ≥ 3` the anchor vanishes on the values of `l_n`,
because these values have positive degree (`BracketLaw.anchor_higher`).

The suspension is bijective (`suspension_bijective`). So the operations `l_n` determine the map
`s.q`, and `s` is determined by the operations `l_n` and the anchor
(`eq_of_homologicalBrackets_of_partAnchor`). Conversely, all operations `l_n` with an anchor which
satisfy the laws of Section 2 come from exactly one `L∞`-algebroid `s`. This is the theorem
`existsUnique_homologicalBrackets_partAnchor` in the file
`GlobalResolutions/HomologicalAlgebroids.lean`.

Then we describe the differential on the free graded commutative algebra on the dual modules, which
belongs to `s`, in terms of the brackets and the anchor. Let `b` be the coderivation of the words
which is given by the brackets, and let `ϑ` be the cochain of degree one which is given by the
anchor. For a cochain `φ` of degree `p` the differential is

`Q φ = (-1) ^ (p + 1) φ ∘ b + ϑ ⋆ φ`.

This is the definition of the Chevalley–Eilenberg differential in Section 2 of the paper. So
`splitDifferential e neg s` is the differential of the paper for the `L∞`-algebroid `s`.

## Main definitions

* `suspension e`: the suspension `σ` from the sum of the modules `G i` to the module of `s`.
* `homologicalBrackets e neg s`: the operations `l_n`.
* `bracketCoderivation e neg s`: the coderivation `b`.
* `partAnchor e s`, `anchorForm e s`: the anchor on `G 0`, and the cochain `ϑ`.

## Main results

* `suspension_bijective`: the suspension is bijective.
* `bracketLaw_homologicalBrackets`, `suspension_homologicalBrackets`: the symmetry and the degrees
  of the operations `l_n`, and their relation to `s.q`.
* `jacobi_homologicalBrackets`: the equation `∂² = 0` and the Jacobi identities.
* `eq_of_homologicalBrackets_of_partAnchor`: the operations `l_n` and the anchor determine `s`.
* `anchorIdentities_homologicalBrackets`: the anchor is compatible with `∂` and with `l_2`.
* `homologicalBrackets_pair_smul`, `homologicalBrackets_smul`: the Leibniz rules.
* `realPairing_splitDifferential`: the formula for the differential.
-/

@[expose] public section

open DirectSum HolFol
open GlobalResolutions.Kernel.Balanced
open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A W : Type*} [CommRing A] [Algebra ℝ A] [AddCommGroup W] [Module ℝ W] [Module A W]
  [IsScalarTower ℝ A W] {𝓦 : GrModule (Cdga.ofComm ℝ A) W}
  {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] [∀ i, Module ℝ (G i)]
  [∀ i, IsScalarTower ℝ A (G i)] (e : ∀ i : ℕ, G i ≃ₗ[A] 𝓦.baseGr (-(i + 1)))
  (neg : ∀ n, 0 ≤ n → 𝓦.gr n = ⊥) (s : LInfAlgebroid 𝓦)

/-! ### The suspension -/

/-- **The suspension.** An element of `G i` is sent to the corresponding element of degree
`-(i + 1)` of the graded module `𝓦`. This is the map `σ : E → E[1]`. -/
def suspension : (⨁ i, G i) →ₗ[A] W :=
  DirectSum.toModule A ℕ W fun i => (𝓦.baseGr (-(i + 1))).subtype ∘ₗ (e i).toLinearMap

theorem suspension_of (i : ℕ) (x : G i) :
    suspension e (DirectSum.of G i x) = gradedLetter e i x := DirectSum.toModule_lof A i x

theorem letterSymbol_suspension (x : ⨁ i, G i) :
    letterSymbol e (suspension e x) = linearPart ℝ G x := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | of i x => rw [suspension_of, letterSymbol_gradedLetter, linearPart_of]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem suspension_injective : Function.Injective (suspension e) := fun x y h =>
  linearPart_injective ℝ G <| by
    rw [← letterSymbol_suspension e, ← letterSymbol_suspension e, h]

include neg in
/-- **The suspension is bijective**, because a graded module in negative degrees is the sum of its
parts. -/
theorem suspension_bijective : Function.Bijective (suspension e) := by
  refine ⟨suspension_injective e, fun x => ?_⟩
  induction x using Decomposition.inductionOn 𝓦.gr with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add _ _ _⟩
  | @homogeneous j x =>
    rcases eq_zero_or_exists_gradedLetter e neg x.2 with h | ⟨i, -, y, h⟩
    · exact ⟨0, (map_zero _).trans h.symm⟩
    · exact ⟨DirectSum.of G i y, (suspension_of e i y).trans h⟩

/-- The isomorphism of the words sends a product of generators to the product of the letters. -/
theorem wordsEquiv_wordValue (w : List (Σ i, G i)) :
    wordsEquiv e neg (wordValue ℝ w) =
      (w.map fun x => GSym.ι 𝓦.gr (gradedLetter e x.1 x.2)).prod := by
  induction w with
  | nil => exact map_one (wordsEquiv e neg)
  | cons x w ih =>
    rw [wordValue_cons, map_mul (wordsEquiv e neg), wordsEquiv_symbol, ih, List.map_cons,
      List.prod_cons]

/-- The isomorphism of the words commutes with the projections to the letters. -/
theorem letter_wordsEquiv (z : Split ℝ G) :
    GSym.letter 𝓦.gr (wordsEquiv e neg z) = suspension e (cogeneratorProjection ℝ G z) := by
  refine LinearMap.congr_fun (f := GSym.letter 𝓦.gr ∘ₗ (wordsEquiv e neg).toLinearMap)
    (g := (suspension e).restrictScalars ℝ ∘ₗ cogeneratorProjection ℝ G)
    (word_ext ℝ G W fun w => ?_) z
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, LinearMap.restrictScalars_apply]
  have h0 (hw : w.length ≠ 1) : cogeneratorProjection ℝ G (wordValue ℝ w) = 0 :=
    linearPart_injective ℝ G (by
      rw [linearPart_cogeneratorProjection, arityProjection_word, ite_eq_right hw, map_zero])
  match w with
  | [] =>
    rw [h0 (by simp), map_zero, wordValue_nil, map_one (wordsEquiv e neg), GSym.letter_one]
  | [⟨i, x⟩] =>
    rw [wordValue_cons, wordValue_nil, mul_one, wordsEquiv_symbol, GSym.letter_ι,
      ← linearPart_of, cogeneratorProjection_linearPart, suspension_of]
  | ⟨i, x⟩ :: ⟨j, y⟩ :: w =>
    rw [h0 (by simp), map_zero, wordValue_cons ℝ i x, wordValue_cons ℝ j y,
      map_mul (wordsEquiv e neg), map_mul (wordsEquiv e neg), wordsEquiv_symbol,
      wordsEquiv_symbol, GSym.letter_ι_mul, GSym.counit_ι_mul, zero_smul]

/-! ### The brackets -/

/-- **The coderivation of the brackets.** The brackets of `s` define a coderivation of the words of
`𝓦`. This is the same coderivation on the words of the modules `G i`. -/
def bracketCoderivation : Module.End ℝ (Split ℝ G) :=
  (wordsEquiv e neg).symm.toLinearMap ∘ₗ GSym.coder s.q ∘ₗ (wordsEquiv e neg).toLinearMap

theorem wordsEquiv_bracketCoderivation (z : Split ℝ G) :
    wordsEquiv e neg (bracketCoderivation e neg s z) = GSym.coder s.q (wordsEquiv e neg z) :=
  (wordsEquiv e neg).apply_symm_apply _

/-- The coderivation of the brackets lowers the weight by one. -/
theorem hasWeightShift_bracketCoderivation :
    HasWeightShift G (-1) (bracketCoderivation e neg s) := by
  intro d z hz
  rw [homogeneous_iff_wordsEquiv_mem e neg, wordsEquiv_bracketCoderivation, neg_add, neg_neg]
  exact GSym.isHomog_coder s.isHomog_q _ _ (wordsEquiv_mem e neg hz)

/-- The coderivation of the brackets satisfies the product rule with respect to the coproduct. -/
theorem coderivationLaw_bracketCoderivation :
    CoderivationLaw G (-1) (bracketCoderivation e neg s) := by
  intro z
  let φ := TensorProduct.map (wordsEquiv e neg).toLinearMap (wordsEquiv e neg).toLinearMap
  have hφ : Function.Injective φ :=
    (TensorProduct.congr (wordsEquiv e neg).toLinearEquiv
      (wordsEquiv e neg).toLinearEquiv).injective
  refine hφ ?_
  rw [← comul_wordsEquiv, wordsEquiv_bracketCoderivation, GSym.comul_coder s.isHomog_q,
    comul_wordsEquiv]
  refine LinearMap.congr_fun (f := (TensorProduct.map (GSym.coder s.q) .id +
    TensorProduct.map (sg (GSym.gr 𝓦.gr) 1) (GSym.coder s.q)) ∘ₗ φ)
    (g := φ ∘ₗ coderivationTensor G (-1) (bracketCoderivation e neg s))
    (TensorProduct.ext' fun u v => ?_) (coproduct G z)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, coderivationTensor_tmul, map_add]
  simp only [φ, TensorProduct.map_tmul, LinearMap.add_apply, AlgEquiv.toLinearMap_apply,
    LinearMap.id_apply, wordsEquiv_bracketCoderivation, wordsEquiv_weightSign, sg_neg]

/-- The square of the coderivation of the brackets is zero. -/
theorem bracketCoderivation_sq : bracketCoderivation e neg s ^ 2 = 0 := by
  refine LinearMap.ext fun z => (wordsEquiv e neg).injective ?_
  rw [pow_two]
  change wordsEquiv e neg (bracketCoderivation e neg s (bracketCoderivation e neg s z)) = _
  rw [wordsEquiv_bracketCoderivation, wordsEquiv_bracketCoderivation, s.coder_coder]
  exact (map_zero (wordsEquiv e neg)).symm

/-- **The brackets in homological degrees.** The value on a list `[x_1, …, x_n]` of elements of the
sum of the modules `G i` is the bracket `l_n(x_1, …, x_n)` of the paper. The formula in terms of the
map `s.q` is `suspension_homologicalBrackets`. -/
def homologicalBrackets : List (⨁ i, G i) → ⨁ i, G i := bracketsOf G (bracketCoderivation e neg s)

/-- The bracket `l_n` is linear over `ℝ` in each argument, it is graded antisymmetric and it has the
degree `n - 2`. -/
theorem bracketLaw_homologicalBrackets : BracketLaw G (homologicalBrackets e neg s) :=
  (hasWeightShift_bracketCoderivation e neg s).bracketsOf

/-- The coderivation which belongs to the brackets `l_n` is the coderivation of `s`. -/
theorem coderivation_homologicalBrackets :
    (bracketLaw_homologicalBrackets e neg s).coderivation = bracketCoderivation e neg s :=
  (coderivationLaw_bracketCoderivation e neg s).coderivation_bracketsOf
    (hasWeightShift_bracketCoderivation e neg s)

/-- **The relation between the two notations for the brackets.** For homogeneous elements
`x_1, …, x_n` of degrees `d_1, …, d_n` the suspension of `l_n(x_1, …, x_n)` is
`(-1) ^ (∑ (n - k) d_k) q (σ x_1 ⋯ σ x_n)`. -/
theorem suspension_homologicalBrackets (w : List (Σ i, G i)) :
    suspension e (homologicalBrackets e neg s (slotInputs G w)) =
      koszul (decalage (slotDegrees w)) •
        s.q (w.map fun x => GSym.ι 𝓦.gr (gradedLetter e x.1 x.2)).prod := by
  have h := (bracketLaw_homologicalBrackets e neg s).component_slots w
  have hc : (bracketLaw_homologicalBrackets e neg s).component =
      (cogeneratorProjection ℝ G).comp (bracketCoderivation e neg s) :=
    (hasWeightShift_bracketCoderivation e neg s).component_bracketsOf
  rw [hc, LinearMap.comp_apply] at h
  have h' : homologicalBrackets e neg s (slotInputs G w) = koszul (decalage (slotDegrees w)) •
      cogeneratorProjection ℝ G (bracketCoderivation e neg s (wordValue ℝ w)) := by
    rw [h, smul_smul, koszul_sq, one_smul]
  rw [h', map_zsmul, ← letter_wordsEquiv e neg, wordsEquiv_bracketCoderivation, GSym.letter_coder,
    wordsEquiv_wordValue]

/-- **The Jacobi identities.** The differential `∂ = -l_1` has square zero, and the brackets satisfy
the Jacobi identities of the paper. -/
theorem jacobi_homologicalBrackets :
    (bracketLaw_homologicalBrackets e neg s).differential ^ 2 = 0 ∧
      JacobiIdentities G (homologicalBrackets e neg s) :=
  ((coderivationLaw_bracketCoderivation e neg s).jacobi_iff
    (hasWeightShift_bracketCoderivation e neg s)).mp (bracketCoderivation_sq e neg s)

/-- The suspension anticommutes with the differentials: `σ (∂ x) = -q (σ x)`. -/
theorem suspension_differential (x : ⨁ i, G i) :
    suspension e ((bracketLaw_homologicalBrackets e neg s).differential x) =
      -s.q (GSym.ι 𝓦.gr (suspension e x)) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, neg_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, map_add, neg_add]
  | of i x =>
    have h := suspension_homologicalBrackets e neg s [⟨i, x⟩]
    have hd : decalage (slotDegrees ([⟨i, x⟩] : List (Σ i, G i))) = 0 := by
      simp [slotDegrees, decalage]
    rw [hd, koszul_zero, one_smul, slotInputs, List.map_cons, List.map_nil,
      (bracketLaw_homologicalBrackets e neg s).unary, map_neg, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] at h
    rw [suspension_of, ← h, neg_neg]

/-! ### The anchor -/

/-- The anchor of `s` on `G 0`. It is linear over `A`. -/
def partAnchor : G 0 →ₗ[A] Derivation ℝ A A :=
  s.anchor ∘ₗ (𝓦.baseGr (-((0 : ℕ) + 1))).subtype ∘ₗ (e 0).toLinearMap

theorem partAnchor_apply (x : G 0) : partAnchor e s x = s.anchor (gradedLetter e 0 x) := rfl

/-- The cochain `ϑ` of degree one which is given by the anchor. Its value on a letter `x` of `G 0`
is the derivation `ρ x` of `A`, and it is zero on all other words. -/
def anchorForm : Split ℝ G →ₗ[ℝ] Module.End ℝ A :=
  anchorCochain G ((partAnchor e s).restrictScalars ℝ)

/-- The map `s.Q`, which contains all anchors of `s`, is given by the anchor on `G 0`. -/
theorem Q_wordsEquiv (a : A) (z : Split ℝ G) :
    s.Q a (wordsEquiv e neg z) = anchorForm e s z a := by
  induction z using (grading ℝ G).grade.induction with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; rfl
  | hom d z hz =>
    have hz : Homogeneous ℝ G d z := hz
    by_cases hd : d = 1
    · obtain ⟨x, rfl⟩ := hz.linear hd
      rw [wordsEquiv_symbol, anchorForm, anchorCochain_symbol]
      rfl
    · rw [s.Q_eq_zero_of_ne a (i := -d) (by omega) (wordsEquiv_mem e neg hz), anchorForm,
        anchorCochain_degree G _ hz (Ne.symm hd)]
      rfl

/-- **The operations `l_n` and the anchor determine the `L∞`-algebroid.** Let `s` and `t` be
`L∞`-algebroids on `𝓦` with the same operations `l_n` and the same anchor on `G 0`. Then `s = t`.
Each word of `𝓦` is a linear combination of products of suspensions of homogeneous elements. So the
map `s.q` is given by the operations `l_n` (`suspension_homologicalBrackets`), and the map `s.Q` is
given by the anchor (`Q_wordsEquiv`). -/
theorem eq_of_homologicalBrackets_of_partAnchor {s t : LInfAlgebroid 𝓦}
    (hl : homologicalBrackets e neg s = homologicalBrackets e neg t)
    (hρ : partAnchor e s = partAnchor e t) : s = t := by
  refine LInfAlgebroid.eq_of_q_of_Q (LinearMap.ext fun c => ?_)
    (LinearMap.ext fun a => LinearMap.ext fun c => ?_)
  · obtain ⟨z, rfl⟩ := (wordsEquiv e neg).surjective c
    refine LinearMap.congr_fun (f := s.q ∘ₗ (wordsEquiv e neg).toLinearMap)
      (g := t.q ∘ₗ (wordsEquiv e neg).toLinearMap) (word_ext ℝ G W fun w => ?_) z
    have h := suspension_homologicalBrackets e neg s w
    rw [hl, suspension_homologicalBrackets, ← wordsEquiv_wordValue e neg] at h
    have h' := congrArg (koszul (decalage (slotDegrees w)) • ·) h
    simp only [smul_smul, koszul_sq, one_smul] at h'
    exact h'.symm
  · obtain ⟨z, rfl⟩ := (wordsEquiv e neg).surjective c
    rw [Q_wordsEquiv, Q_wordsEquiv, anchorForm, anchorForm, hρ]

/-- The action of the anchor on the real cochains in the two packages. -/
theorem ins_wordsEquiv (F : GSym 𝓦.gr →ₗ[ℝ] A) (z : Split ℝ G) :
    GSym.ins F s.Q (wordsEquiv e neg z) =
      cochainAction G (anchorForm e s) (F ∘ₗ (wordsEquiv e neg).toLinearMap) z := by
  rw [cochainAction_eq, signedCup_apply, GSym.ins, LinearMap.comp_apply, comul_wordsEquiv]
  refine LinearMap.congr_fun (f := TensorProduct.lift (s.Q ∘ₗ F) ∘ₗ
    TensorProduct.map (wordsEquiv e neg).toLinearMap (wordsEquiv e neg).toLinearMap)
    (TensorProduct.ext' fun u v => ?_) (coproduct G z)
  rw [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul, reversedEval_tmul]
  exact Q_wordsEquiv e neg s _ v

/-- **The differential of real cochains in the two packages.** Let `φ` be a cochain of degree `n`
with values in `A` which is linear over `ℝ`. The Chevalley–Eilenberg differential `s.ceD n φ` is
given by the operator of the paper for the coderivation of the brackets and the cochain of the
anchor. -/
theorem ceD_wordsEquiv {n : ℤ} {φ : GSym 𝓦.gr →ₗ[ℝ] A}
    (hφ : IsHomog (GSym.gr 𝓦.gr) (Cdga.ofComm ℝ A).gr n φ) :
    s.ceD n φ ∘ₗ (wordsEquiv e neg).toLinearMap =
      ceOperator G (bracketLaw_homologicalBrackets e neg s).coderivation (anchorForm e s)
        (φ ∘ₗ (wordsEquiv e neg).toLinearMap) := by
  have hc : CochainDegree G n (φ ∘ₗ (wordsEquiv e neg).toLinearMap) := fun d z hz hn =>
    (Cdga.mem_ofComm_gr.mp (hφ _ _ (wordsEquiv_mem e neg hz))).resolve_left (by omega)
  rw [coderivation_homologicalBrackets,
    hc.ceOperator_eq (hasWeightShift_bracketCoderivation e neg s)]
  refine LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, s.ceD_apply, ins_wordsEquiv,
    ← wordsEquiv_bracketCoderivation, negOnePow_smul_eq_koszul_smul, koszul_add_one, neg_smul,
    LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, sub_eq_neg_add]
  rfl

/-- The constant cochains in the two packages. -/
theorem constCochain_wordsEquiv (a : A) :
    constCochain 𝓦.gr a ∘ₗ (wordsEquiv e neg).toLinearMap = functionCochain G a := by
  have h : CochainDegree G 0 (constCochain 𝓦.gr a ∘ₗ (wordsEquiv e neg).toLinearMap) :=
    fun d z hz hn => (Cdga.mem_ofComm_gr.mp (isHomog_constCochain (Cdga.mem_ofComm_gr_zero a) _ _
      (wordsEquiv_mem e neg hz))).resolve_left (by omega)
  rw [h.eq_function]
  refine congrArg (functionCochain G) ?_
  rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_one (wordsEquiv e neg),
    constCochain_apply, GSym.counit_one, one_smul]

/-- **The anchor is compatible with the brackets.** The anchor vanishes on the image of `∂`, and it
sends the bracket `l_2(x, y)` to the commutator of the derivations of `x` and `y`. Here the anchor
is extended by zero to the sum of the modules `G i`. -/
theorem anchorIdentities_homologicalBrackets :
    AnchorIdentities G ((partAnchor e s).restrictScalars ℝ)
      (bracketLaw_homologicalBrackets e neg s).differential (homologicalBrackets e neg s) := by
  refine ((bracketLaw_homologicalBrackets e neg s).anchor_functions_iff _ _
    (bracketLaw_homologicalBrackets e neg s).unary).mp fun a => ?_
  have ha := isHomog_constCochain (𝒱 := 𝓦.gr) (Cdga.mem_ofComm_gr_zero (k := ℝ) a)
  have h₁ := ceD_wordsEquiv e neg s ha
  have h₂ := ceD_wordsEquiv e neg s (s.isHomog_ceD ha)
  rw [s.ceD_ceD ha, h₁, constCochain_wordsEquiv] at h₂
  exact h₂.symm

/-! ### The Leibniz rules -/

/-- The brackets with a multiple `a y` in the last place, for an element `a` of `A`. The second term
is zero unless the list `w` of the other arguments consists of a single element of `G 0`. -/
theorem homologicalBrackets_append_smul (w : List (Σ i, G i)) (j : ℕ) (a : A) (y : G j) :
    homologicalBrackets e neg s (slotInputs G (w ++ [⟨j, a • y⟩])) =
      a • homologicalBrackets e neg s (slotInputs G (w ++ [⟨j, y⟩])) +
        anchorForm e s (wordValue ℝ w) a • DirectSum.of G j y := by
  refine suspension_injective e ?_
  have hd (z : G j) : slotDegrees (w ++ [⟨j, z⟩]) = slotDegrees w ++ [(j : ℤ)] := by
    simp [slotDegrees]
  have hq (z : G j) : s.q ((w ++ [(⟨j, z⟩ : Σ i, G i)]).map
      fun x => GSym.ι 𝓦.gr (gradedLetter e x.1 x.2)).prod = koszul (degree j * inputWeight w) •
        s.q (GSym.ι 𝓦.gr (gradedLetter e j z) * wordsEquiv e neg (wordValue ℝ w)) := by
    rw [← wordsEquiv_wordValue e neg, wordValue_insert, wordValue_nil, mul_one, map_zsmul,
      map_zsmul, map_mul (wordsEquiv e neg), wordsEquiv_symbol]
  have hs : koszul (decalage (slotDegrees w ++ [(j : ℤ)])) • anchorForm e s (wordValue ℝ w) a =
      anchorForm e s (wordValue ℝ w) a := by
    by_cases hw : ∃ x : G 0, w = [⟨0, x⟩]
    · obtain ⟨x, rfl⟩ := hw
      rw [show decalage (slotDegrees ([⟨0, x⟩] : List (Σ i, G i)) ++ [(j : ℤ)]) = 0 by
        simp [slotDegrees, decalage], koszul_zero, one_smul]
    · rw [anchorForm, anchorCochain_other G _ w fun x h => hw ⟨x, h⟩, LinearMap.zero_apply,
        smul_zero]
  rw [suspension_homologicalBrackets, map_add, map_smul, suspension_homologicalBrackets, map_smul,
    suspension_of, hd, hd, hq, hq, gradedLetter_smul,
    s.leibniz (Cdga.mem_ofComm_gr_zero a) (gradedLetter_mem e j y), Int.negOnePow_zero, one_smul,
    sg_apply (wordsEquiv_mem e neg (wordValue_homogeneous ℝ w)), map_units_smul, Q_wordsEquiv,
    negOnePow_smul_eq_koszul_smul, neg_mul_neg]
  change _ • koszul (degree j * inputWeight w) •
    (_ + (koszul (degree j * inputWeight w) • _) • _) = _
  rw [smul_assoc (koszul _) (anchorForm e s (wordValue ℝ w) a), smul_add (koszul _),
    smul_smul (koszul _) (koszul _), koszul_sq, one_smul, smul_add,
    ← smul_assoc (koszul _) (anchorForm e s (wordValue ℝ w) a), hs,
    smul_comm (koszul (degree j * inputWeight w)) a, smul_comm (koszul _) a]

/-- **The Leibniz rule for the bracket `l_2`**: `l_2(x, a y) = a l_2(x, y) + ρ(x)(a) y`, for
homogeneous `x` and `y`. The anchor `ρ` is extended by zero to the sum of the modules `G i`. -/
theorem homologicalBrackets_pair_smul (i j : ℕ) (x : G i) (a : A) (y : G j) :
    homologicalBrackets e neg s [DirectSum.of G i x, DirectSum.of G j (a • y)] =
      a • homologicalBrackets e neg s [DirectSum.of G i x, DirectSum.of G j y] +
        anchorEnd G ((partAnchor e s).restrictScalars ℝ) (DirectSum.of G i x) a •
          DirectSum.of G j y := by
  have h := homologicalBrackets_append_smul e neg s [⟨i, x⟩] j a y
  rw [wordValue_cons, wordValue_nil, mul_one, ← linearPart_of, anchorForm,
    anchorCochain_linearPart] at h
  exact h

/-- **The Leibniz rule for the other brackets**: `l_n(x_1, …, a x_n) = a l_n(x_1, …, x_n)` for
`n ≠ 2` and homogeneous elements. For `n = 1` this says that the differential `∂` is linear over
`A`. -/
theorem homologicalBrackets_smul (w : List (Σ i, G i)) (hw : w.length ≠ 1) (j : ℕ) (a : A)
    (y : G j) :
    homologicalBrackets e neg s (slotInputs G (w ++ [⟨j, a • y⟩])) =
      a • homologicalBrackets e neg s (slotInputs G (w ++ [⟨j, y⟩])) := by
  rw [homologicalBrackets_append_smul, anchorForm, anchorCochain_other G _ w fun x h => hw (by
    rw [h, List.length_singleton]), LinearMap.zero_apply, zero_smul, add_zero]

/-! ### The differential on the free graded commutative algebra -/

section Projective

variable [∀ i, Module.Finite A (G i)] [∀ i, Module.Projective A (G i)]

/-- **The differential in the notation of the paper.** Let `Q` be the differential on the free
graded commutative algebra on the dual modules which corresponds to the Chevalley–Eilenberg
differential of `s`. An element `f` of weight `p` is considered as a cochain by the normalized
pairing with words. Then `Q f = (-1) ^ (p + 1) f ∘ b + ϑ ⋆ f`, where `b` is the coderivation which
is given by the brackets `l_n`, and `ϑ` is the cochain of the anchor. -/
theorem realPairing_splitDifferential {p : ℤ} {f : Split A (duals A G)}
    (hf : Homogeneous A (duals A G) p f) :
    realPairing A G ((splitDifferential e neg s).toLinearMap f) =
      koszul (p + 1) •
          (realPairing A G f).comp (bracketLaw_homologicalBrackets e neg s).coderivation +
        cochainAction G (anchorForm e s) (realPairing A G f) := by
  have hr (g : Split A (duals A G)) :
      wordPairing e neg g ∘ₗ (wordsEquiv e neg).toLinearMap = realPairing A G g :=
    LinearMap.ext (wordPairing_wordsEquiv e neg g)
  have hc : CochainDegree G p (realPairing A G f) := fun _ _ hz h =>
    (realPairing_weight A G).mpr hf hz h
  rw [← hr, wordPairing_splitDifferential e neg s hf,
    ceD_wordsEquiv e neg s (wordPairing_mem_cochains e neg hf).1, hr,
    hc.ceOperator_eq (bracketLaw_homologicalBrackets e neg s).coderivation_degree]

end Projective

end GlobalResolutions.Kernel.CE
