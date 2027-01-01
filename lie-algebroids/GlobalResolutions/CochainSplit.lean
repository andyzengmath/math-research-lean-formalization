module

public import GlobalResolutions.CochainWords
public import GlobalResolutions.CEGeometricCochains
public import GlobalResolutions.CERealProduct
public import GlobalResolutions.CEFunctionPart
import GlobalResolutions.CEPairingArity
public import HolFol.CochainCdga
public import HolFol.Derivations

/-!
# The algebra of cochains as a free graded commutative algebra

Let `E` be a graded vector bundle over a manifold `M` whose homogeneous parts `E_i` have finite rank
and lie in the degrees `i ≥ 0`. The Chevalley–Eilenberg algebra of an `L∞`-algebroid structure on
`E` has two descriptions:

* the free graded commutative algebra over `C^∞(M)` on the sections of the dual bundles `E_i^*`,
  which have the degree `i + 1`, with a differential `Q`;
* the algebra `HolFol.ceCdga` of the graded symmetric multilinear cochains on the sections of
  `E[1]`.

In this file we prove that the two algebras are isomorphic. Let `A` be a commutative algebra over
`ℝ`, and let `𝓦` be a graded module over `A` which is zero in all degrees `n ≥ 0`. We assume that
the part of `𝓦` of degree `-(i + 1)` is isomorphic to a finitely generated projective module `G i`.
In the example `A` is the algebra of smooth functions, and `G i` is the module of the sections of
`E_i`. The first algebra is `Split A (duals A G)`, and the second one is `HolFol.CEAlg 𝓦`.

A cochain of degree `n` is a functional on the words of `𝓦` which is linear over `A` in each letter
and vanishes on the words whose degree is not `-n`. The letters have negative degrees, so only the
words with at most `n` letters contribute. Since the modules `G i` are finitely generated and
projective, the cochain is a polynomial in elements of the dual modules.

An element `l` of the dual module of `G i` defines the cochain `x ↦ l x` on the letters. It is the
generator `unsigned A G i l`; the normalized generator `symbol A (duals A G) i l` differs from it by
the sign `normSign i`.

## Main definitions

* `wordPairing e neg`: the pairing of the elements of `Split A (duals A G)` with the words of `𝓦`.
* `cochainEquiv e neg n`: the elements of weight `n` are the cochains of degree `n`.
* `splitEquiv e neg`: the isomorphism of the algebras.
* `splitDifferential e neg s`: the differential on `Split A (duals A G)` which belongs to an
  `L∞`-algebroid `s` on `𝓦`.

## Main results

* `mem_cochains_iff`: the cochains as functionals on the words of the modules `G i`.
* `wordPairing_unsigned`: the generators are the linear cochains.
* `wordPairing_mul`: the product of the free algebra is the product of cochains.
* `splitEquiv_algebraMap`: the isomorphism is the identity on `A`.
* `wordPairing_splitDifferential`, `functionPart_splitDifferential`: the differential is the
  Chevalley–Eilenberg differential of `s`, and the differential of a function is given by the
  anchor.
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
  (neg : ∀ n, 0 ≤ n → 𝓦.gr n = ⊥) {n m : ℤ}

/-! ### Multilinear cochains -/

/-- A letter in a word can be moved to the first place, with the Koszul sign. -/
theorem wordValue_insert (v w : List (Σ i, G i)) (i : ℕ) (x : G i) :
    wordValue ℝ (v ++ ⟨i, x⟩ :: w) = koszul (degree i * inputWeight v) •
      (symbol ℝ G i x * (wordValue ℝ v * wordValue ℝ w)) := by
  rw [wordValue_append, wordValue_cons, ← mul_assoc, ← mul_assoc,
    symbol_comm ℝ G i x (wordValue_homogeneous ℝ v), smul_mul_assoc, smul_smul, koszul_sq, one_smul]

/-- **The cochains of degree `n` as functionals on `Split ℝ G`.** A linear map `φ` from the words of
`𝓦` to `A` is a cochain of degree `n` if and only if it is linear over `A` in each letter and
vanishes on the words whose weight is not `n`. -/
theorem mem_cochains_iff {φ : GSym 𝓦.gr →ₗ[ℝ] A} : φ ∈ cochains 𝓦 n ↔
    (∀ (v w : List (Σ i, G i)) i (a : A) (x : G i),
      φ (wordsEquiv e neg (wordValue ℝ (v ++ ⟨i, a • x⟩ :: w))) =
        a • φ (wordsEquiv e neg (wordValue ℝ (v ++ ⟨i, x⟩ :: w)))) ∧
      ∀ {d z}, Homogeneous ℝ G d z → n ≠ d → φ (wordsEquiv e neg z) = 0 := by
  constructor
  · rintro ⟨hd, hl⟩
    constructor
    · intro v w i a x
      have h := hl (Cdga.mem_ofComm_gr_zero (k := ℝ) a) (gradedLetter e i x)
        (wordsEquiv e neg (wordValue ℝ v * wordValue ℝ w))
      rw [mul_zero, Int.negOnePow_zero, one_smul, ← gradedLetter_smul, ← wordsEquiv_symbol e neg,
        ← wordsEquiv_symbol e neg, ← map_mul, ← map_mul] at h
      rw [wordValue_insert, wordValue_insert, map_zsmul, map_zsmul, map_zsmul, map_zsmul, h,
        smul_comm]
    · intro d z hz hn
      have h := hd _ _ (wordsEquiv_mem e neg hz)
      exact (Cdga.mem_ofComm_gr.mp h).resolve_left (by omega)
  · rintro ⟨hl, hd⟩
    constructor
    · intro d c hc
      rw [Cdga.mem_ofComm_gr, or_iff_not_imp_left]
      intro hn
      have h := hd (homogeneous_wordsEquiv_symm e neg hc) (by omega)
      rwa [AlgEquiv.apply_symm_apply] at h
    · intro i a ha x c
      rcases Cdga.mem_ofComm_gr.mp ha with rfl | rfl
      swap
      · rw [zero_smul, map_zero, zero_mul, map_zero, zero_smul]
        exact (smul_zero _).symm
      rw [mul_zero, Int.negOnePow_zero, one_smul]
      induction x using Decomposition.inductionOn 𝓦.gr with
      | zero => rw [smul_zero, map_zero, zero_mul, map_zero, smul_zero]
      | add x y hx hy =>
        rw [smul_add, map_add, map_add, add_mul, add_mul, map_add, map_add, hx, hy, smul_add]
      | @homogeneous j x =>
        rcases eq_zero_or_exists_gradedLetter e neg x.2 with h | ⟨i, rfl, y, h⟩
        · rw [h, smul_zero, map_zero, zero_mul, map_zero, smul_zero]
        rw [← h, ← gradedLetter_smul, ← wordsEquiv_symbol e neg, ← wordsEquiv_symbol e neg]
        obtain ⟨z, rfl⟩ := (wordsEquiv e neg).surjective c
        rw [← map_mul, ← map_mul]
        let w : Split ℝ G →ₗ[ℝ] A := φ ∘ₗ (wordsEquiv e neg).toLinearMap
        refine LinearMap.congr_fun (f := w ∘ₗ LinearMap.mulLeft ℝ (symbol ℝ G i (a • y)))
          (g := (LinearMap.lsmul A A a).restrictScalars ℝ ∘ₗ w ∘ₗ
            LinearMap.mulLeft ℝ (symbol ℝ G i y)) (word_ext ℝ G A fun u => ?_) z
        have h := hl [] u i a y
        rw [List.nil_append, List.nil_append, wordValue_cons, wordValue_cons] at h
        exact h

/-- The pairing of the elements of `Split A (duals A G)` with the words of `𝓦`. -/
def wordPairing : Split A (duals A G) →ₗ[ℝ] GSym 𝓦.gr →ₗ[ℝ] A :=
  LinearMap.lcomp ℝ A (wordsEquiv e neg).symm.toLinearMap ∘ₗ (realPairing A G).restrictScalars ℝ

theorem wordPairing_wordsEquiv (f : Split A (duals A G)) (z : Split ℝ G) :
    wordPairing e neg f (wordsEquiv e neg z) = realPairing A G f z :=
  congrArg (realPairing A G f) ((wordsEquiv e neg).symm_apply_apply z)

/-- **The generators are the linear cochains.** Let `α : W → A` be a linear map over `A` which
vanishes on the parts of `𝓦` whose degree is not `-(i + 1)`. The cochain which sends a letter `x` to
`α x`, and which vanishes on the words whose number of letters is not one, is the pairing with the
generator of the restriction of `α` to `G i`. -/
theorem wordPairing_unsigned (i : ℕ) (α : W →ₗ[A] A)
    (hα : ∀ j, j ≠ i → ∀ x, α (gradedLetter e j x) = 0) :
    wordPairing e neg (unsigned A G i (α ∘ₗ (𝓦.baseGr (-(i + 1))).subtype ∘ₗ (e i).toLinearMap)) =
      α.restrictScalars ℝ ∘ₗ GSym.letter 𝓦.gr := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨z, rfl⟩ := (wordsEquiv e neg).surjective c
  rw [wordPairing_wordsEquiv]
  refine LinearMap.congr_fun (g := (α.restrictScalars ℝ ∘ₗ GSym.letter 𝓦.gr) ∘ₗ
    (wordsEquiv e neg).toLinearMap) (word_ext ℝ G A fun w => ?_) z
  rw [realPairing_apply, inputMap_wordValue]
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, LinearMap.restrictScalars_apply]
  match w with
  | [] =>
    rw [wordValue_nil, wordValue_nil, map_one (wordsEquiv e neg), GSym.letter_one, map_zero]
    exact pairing_symbol_empty A G i _
  | [⟨j, x⟩] =>
    rw [wordValue_cons, wordValue_cons, wordValue_nil, wordValue_nil, mul_one, mul_one,
      wordsEquiv_symbol, GSym.letter_ι]
    obtain rfl | h := eq_or_ne j i
    · exact pairing_unsigned A G j _ x
    · rw [hα j h x]
      exact pairing_symbol_ne A G h.symm _ x
  | ⟨j, x⟩ :: ⟨k, y⟩ :: w =>
    rw [wordValue_cons ℝ j x, wordValue_cons ℝ k y, map_mul (wordsEquiv e neg),
      map_mul (wordsEquiv e neg), wordsEquiv_symbol, wordsEquiv_symbol, GSym.letter_ι_mul,
      GSym.counit_ι_mul, zero_smul, map_zero]
    exact pairing_symbol_arity A G i _ _ (by simp)

/-- **The pairing with a product.** The product of the algebra `Split A (duals A G)` corresponds to
the product of cochains. -/
theorem wordPairing_mul (f : Split A (duals A G)) {g : Split A (duals A G)}
    (hg : Homogeneous A (duals A G) m g) :
    wordPairing e neg (f * g) = cup m (wordPairing e neg f) (wordPairing e neg g) := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨z, rfl⟩ := (wordsEquiv e neg).surjective c
  rw [wordPairing_wordsEquiv, realPairing_mul_weight A G f hg]
  change _ = LinearMap.mul' ℝ A (TensorProduct.map (wordPairing e neg f ∘ₗ sg (GSym.gr 𝓦.gr) m)
    (wordPairing e neg g) (GSym.comul (wordsEquiv e neg z)))
  rw [comul_wordsEquiv, ← LinearMap.comp_apply (TensorProduct.map _ _) (TensorProduct.map _ _),
    ← TensorProduct.map_comp]
  have h₁ : (wordPairing e neg f ∘ₗ sg (GSym.gr 𝓦.gr) m) ∘ₗ (wordsEquiv e neg).toLinearMap =
      realPairing A G f ∘ₗ weightSign G m := LinearMap.ext fun u => by
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
    rw [← wordsEquiv_weightSign, wordPairing_wordsEquiv]
  have h₂ : wordPairing e neg g ∘ₗ (wordsEquiv e neg).toLinearMap = realPairing A G g :=
    LinearMap.ext (wordPairing_wordsEquiv e neg g)
  rw [h₁, h₂]

variable [∀ i, Module.Finite A (G i)] [∀ i, Module.Projective A (G i)]

/-- An element of `Split A (duals A G)` is determined by its pairings with the words. -/
theorem wordPairing_injective : Function.Injective (wordPairing (A := A) e neg) := fun f g h =>
  realPairing_injective A G <| LinearMap.ext fun z => by
    rw [← wordPairing_wordsEquiv e neg, ← wordPairing_wordsEquiv e neg, h]

/-- The pairing with an element of weight `n` is a cochain of degree `n`. -/
theorem wordPairing_mem_cochains {f : Split A (duals A G)} (hf : Homogeneous A (duals A G) n f) :
    wordPairing e neg f ∈ cochains 𝓦 n := by
  refine (mem_cochains_iff e neg).mpr ⟨fun v w i a x => ?_, fun hz hn => ?_⟩
  · rw [wordPairing_wordsEquiv, wordPairing_wordsEquiv]
    exact ((realPairing_iff A G _).mp
      ⟨f, rfl, fun _ h => realPairing_injective A G h⟩).1 v w i a x
  · rw [wordPairing_wordsEquiv]
    exact (realPairing_weight A G).mpr hf hz hn

/-- Each cochain of degree `n` is given by the pairing with an element of weight `n`. -/
theorem exists_wordPairing_eq {φ : GSym 𝓦.gr →ₗ[ℝ] A} (hφ : φ ∈ cochains 𝓦 n) :
    ∃ f, Homogeneous A (duals A G) n f ∧ wordPairing e neg f = φ := by
  obtain ⟨hl, hd⟩ := (mem_cochains_iff e neg).mp hφ
  obtain ⟨f, hf, -⟩ := (realPairing_iff A G (φ ∘ₗ (wordsEquiv e neg).toLinearMap)).mpr
    ⟨hl, n.toNat, fun h hz => hd hz (by omega)⟩
  refine ⟨f, (realPairing_weight A G).mp fun hz hn => ?_, LinearMap.ext fun c => ?_⟩
  · rw [hf]
    exact hd hz hn
  · obtain ⟨z, rfl⟩ := (wordsEquiv e neg).surjective c
    rw [wordPairing_wordsEquiv, hf]
    rfl

/-! ### The isomorphism of the algebras -/

/-- **The cochains of degree `n` are the elements of weight `n` of the free graded commutative
algebra on the dual modules.** -/
def cochainEquiv (n : ℤ) : (grading A (duals A G)).grade.part n ≃ₗ[ℝ] cochains 𝓦 n :=
  .ofBijective ((wordPairing e neg).restrict fun _ hf => wordPairing_mem_cochains e neg hf)
    ⟨fun _ _ h => Subtype.ext (wordPairing_injective e neg (congrArg Subtype.val h)),
      fun φ => by
        obtain ⟨f, hf, h⟩ := exists_wordPairing_eq e neg φ.2
        exact ⟨⟨f, hf⟩, Subtype.ext h⟩⟩

/-- The value of the cochain which belongs to `f` is the pairing with `f`. -/
theorem coe_cochainEquiv (f : (grading A (duals A G)).grade.part n) :
    (cochainEquiv e neg n f : GSym 𝓦.gr →ₗ[ℝ] A) = wordPairing e neg f := rfl

/-- The isomorphism of real vector spaces from `Split A (duals A G)` to the algebra of cochains. -/
def splitLinearEquiv : Split A (duals A G) ≃ₗ[ℝ] CEAlg 𝓦 :=
  let _ := (grading A (duals A G)).grade.decomp
  (decomposeLinearEquiv (grading A (duals A G)).grade.part).trans
    (DFinsupp.mapRange.linearEquiv (cochainEquiv e neg))

theorem splitLinearEquiv_of_mem {f : Split A (duals A G)} (hf : Homogeneous A (duals A G) n f) :
    splitLinearEquiv e neg f = CEAlg.ofCochain n ⟨wordPairing e neg f,
      wordPairing_mem_cochains e neg hf⟩ := by
  let _ := (grading A (duals A G)).grade.decomp
  change DFinsupp.mapRange.linearEquiv (cochainEquiv e neg)
    (decompose (grading A (duals A G)).grade.part f) = _
  rw [decompose_of_mem _ hf]
  exact DFinsupp.mapRange_single (hf := fun i => map_zero (cochainEquiv e neg i))

/-- The pairing with an element `a` of `A` is the constant cochain `a`. -/
theorem wordPairing_algebraMap (a : A) :
    wordPairing e neg (algebraMap A (Split A (duals A G)) a) = constCochain 𝓦.gr a := by
  rw [eq_constCochain_of_nonpos (Cdga.isFormAlgebra_ofComm ℝ A).isNonneg neg le_rfl
    (wordPairing_mem_cochains e neg (.coeff a)), ← map_one (wordsEquiv e neg),
    wordPairing_wordsEquiv, realPairing_one, AlgHom.commutes]
  rfl

/-- **The algebra of cochains is the free graded commutative algebra on the dual modules.** Let `𝓦`
be a graded module over `A` in negative degrees whose part of degree `-(i + 1)` is isomorphic to the
finitely generated projective module `G i`. Then the algebra of the multilinear cochains on `𝓦` is
isomorphic to the algebra `Split A (duals A G)`. -/
def splitEquiv : Split A (duals A G) ≃ₐ[ℝ] CEAlg 𝓦 :=
  .ofLinearEquiv (splitLinearEquiv e neg)
    (fun f g => by
      induction f using (grading A (duals A G)).grade.induction with
      | add x y hx hy => rw [add_mul, map_add, map_add, add_mul, hx, hy]
      | hom n f hf =>
        induction g using (grading A (duals A G)).grade.induction with
        | add x y hx hy => rw [mul_add, map_add, map_add, mul_add, hx, hy]
        | hom m g hg =>
          rw [splitLinearEquiv_of_mem e neg hf, splitLinearEquiv_of_mem e neg hg,
            CEAlg.ofCochain_mul_ofCochain, splitLinearEquiv_of_mem e neg (.mul hf hg)]
          exact congrArg (CEAlg.ofCochain (n + m)) (Subtype.ext (wordPairing_mul e neg f hg)))

/-- An element `f` of weight `n` corresponds to the cochain of degree `n` whose values are the
pairings of `f` with the words. -/
theorem splitEquiv_of_mem {f : Split A (duals A G)} (hf : Homogeneous A (duals A G) n f) :
    splitEquiv e neg f =
      CEAlg.ofCochain n ⟨wordPairing e neg f, wordPairing_mem_cochains e neg hf⟩ :=
  splitLinearEquiv_of_mem e neg hf

/-- The cochain of degree `n` which is given by the pairing with `f` corresponds to `f`. -/
theorem splitEquiv_symm_ofCochain {φ : cochains 𝓦 n} {f : Split A (duals A G)}
    (hf : Homogeneous A (duals A G) n f) (h : wordPairing e neg f = φ) :
    (splitEquiv e neg).symm (CEAlg.ofCochain n φ) = f := by
  rw [AlgEquiv.symm_apply_eq, splitEquiv_of_mem e neg hf]
  exact congrArg (CEAlg.ofCochain n) (Subtype.ext h.symm)

/-! ### The differential -/

variable (s : LInfAlgebroid 𝓦)

theorem splitEquiv_mem {f : Split A (duals A G)} (hf : Homogeneous A (duals A G) n f) :
    splitEquiv e neg f ∈ (ceCdga s).gr n := by
  rw [splitEquiv_of_mem e neg hf]
  exact ofCochain_mem_ceCdga_gr s _

theorem splitEquiv_symm_mem {x : CEAlg 𝓦} (hx : x ∈ (ceCdga s).gr n) :
    Homogeneous A (duals A G) n ((splitEquiv e neg).symm x) := by
  obtain ⟨φ, rfl⟩ := hx
  obtain ⟨f, hf, h⟩ := exists_wordPairing_eq e neg φ.2
  rwa [splitEquiv_symm_ofCochain e neg hf h]

/-- The isomorphism is the identity on the functions, that is, on the elements of `A`. -/
theorem splitEquiv_algebraMap (a : A) :
    splitEquiv e neg (algebraMap A (Split A (duals A G)) a) = (ceFunctions s).toAlgHom a := by
  rw [splitEquiv_of_mem e neg (.coeff a), ceFunctions_apply]
  exact congrArg (CEAlg.ofCochain 0) (Subtype.ext (wordPairing_algebraMap e neg a))

/-- **The differential of an `L∞`-algebroid on the free graded commutative algebra on the dual
modules.** It corresponds to the differential of the Chevalley–Eilenberg algebra of `s` under the
isomorphism `splitEquiv`. -/
def splitDifferential : Differential (grading A (duals A G)) where
  toLinearMap := (splitEquiv e neg).symm.toLinearMap ∘ₗ (ceCdga s).d ∘ₗ
    (splitEquiv e neg).toLinearMap
  degree hf := splitEquiv_symm_mem e neg s ((ceCdga s).d_mem (splitEquiv_mem e neg s hf))
  square f := by
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply,
      (ceCdga s).d_d, map_zero]
  leibniz {n f} hf g := by
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
    rw [map_mul, (ceCdga s).d_mul (splitEquiv_mem e neg s hf), map_add, map_mul,
      AlgEquiv.symm_apply_apply, negOnePow_smul_eq_koszul_smul, map_zsmul, map_mul,
      AlgEquiv.symm_apply_apply]

/-- The isomorphism `splitEquiv` commutes with the differentials. -/
theorem splitEquiv_splitDifferential (f : Split A (duals A G)) :
    splitEquiv e neg ((splitDifferential e neg s).toLinearMap f) =
      (ceCdga s).d (splitEquiv e neg f) := (splitEquiv e neg).apply_symm_apply _

/-- The differential in terms of the pairing with words: on the elements of weight `n` it is the
Chevalley–Eilenberg differential `ceD n` of `s`. -/
theorem wordPairing_splitDifferential {f : Split A (duals A G)}
    (hf : Homogeneous A (duals A G) n f) :
    wordPairing e neg ((splitDifferential e neg s).toLinearMap f) =
      s.ceD n (wordPairing e neg f) := by
  have h := splitEquiv_splitDifferential e neg s f
  rw [splitEquiv_of_mem e neg ((splitDifferential e neg s).degree hf), splitEquiv_of_mem e neg hf,
    ceCdga_d_ofCochain] at h
  exact congrArg Subtype.val (CEAlg.ofCochain_injective _ h)

/-- **The anchor.** The differential of a function `a` is the element of weight one which is given
by the derivatives of `a` in the direction of the anchor of `s`. -/
theorem functionPart_splitDifferential (a : A) (x : G 0) :
    functionPart (splitDifferential e neg s) a x = s.anchor (gradedLetter e 0 x) a := by
  have h := LinearMap.congr_fun (wordPairing_splitDifferential e neg s (.coeff a))
    (wordsEquiv e neg (symbol ℝ G 0 x))
  rw [← symbol_functionPart, wordPairing_wordsEquiv, realPairing_symbol, normSign_zero, one_smul,
    wordPairing_algebraMap, s.ceD_const, wordsEquiv_symbol] at h
  exact h

end GlobalResolutions.Kernel.CE
