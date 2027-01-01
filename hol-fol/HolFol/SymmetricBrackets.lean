module

public import HolFol.Composition
public import HolFol.Derivations
public import HolFol.Pullback

/-!
# Symmetric brackets with an anchor, and maps of coalgebras

Let `A` be a commutative algebra over `k`, considered as a dg algebra in degree zero, and let `𝓦` be
a graded module over `A` which is zero in all degrees `i ≥ 0`. An `L∞`-algebroid on `𝓦` consists of
the map `q`, which contains all brackets, and of the Chevalley–Eilenberg differential `Q` of the
functions. This file describes the same structures, and their morphisms, by the data which are
customary for such modules.

**Structures.** The brackets are symmetric operations `β_n` of degree one, `n ≥ 1`. Together they
are one linear map `q : GSym 𝓦.gr → W` of degree one with `q 1 = 0`, and `β_n` is the restriction of
`q` to the words with `n` letters. The anchor is an `A`-linear map `ρ` from `W` to the derivations
of `A`. The laws (`HolFol.SymmetricAlgebroidLaw`) are the following.

* The coderivation of `q` has square zero.
* `ρ` is zero on the elements of degree different from `-1`. Moreover `ρ (β₁ x) = 0` and
  `ρ (β₂ (x, y)) = [ρ x, ρ y]`.
* `β₂ (x, a y) = a β₂ (x, y) + ρ(x)(a) y`, and the operations `β_n` with `n ≠ 2` are linear over
  `A`.

There are no conditions on the anchor of a bracket with three or more inputs, because these brackets
have degree at most `-2`. The `L∞`-algebroids on `𝓦` correspond to the pairs `(q, ρ)` with these
laws (`HolFol.LInfAlgebroid.existsUnique_q_anchor`, `HolFol.LInfAlgebroid.equivSymmetric`).

**Morphisms.** Let `k` contain the rational numbers. A map of graded-symmetric coalgebras is
determined by its part with values in the letters (`HolFol.GSym.eq_expo_of_comul`): a linear map `Φ`
which is compatible with the coproducts, the counits and the elements `1` is the coalgebra map
`expo F` of its part `F` with values in the letters. So the `L∞`-morphisms correspond to the maps
`Φ` of degree zero with these properties which commute with the coderivations, for which the Taylor
coefficients `F` are multilinear over `A`, and for which the linear part of `F` is compatible with
the anchors (`HolFol.SymmetricMorphismLaw`, `HolFol.LInfHom.existsUnique_expo_eq`,
`HolFol.LInfHom.equivSymmetric`).

**Modules in arbitrary degrees.** If `𝓦` can have elements in all degrees, then the same data with
one more condition describe the `L∞`-algebroids without higher anchors. For the structures the
condition says that the anchor annihilates the values of the brackets with three or more inputs
(`HolFol.LInfAlgebroid.existsUnique_q_anchor_of_higher`,
`HolFol.LInfAlgebroid.equivSymmetricOfHigher`). For the morphisms it says that the anchor
annihilates the values of the Taylor coefficients with two or more inputs
(`HolFol.LInfHom.existsUnique_expo_eq_of_higher`, `HolFol.LInfHom.equivSymmetricOfHigher`). In
negative degrees both conditions follow from the degrees.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

/-! ### The coalgebra maps -/

namespace GSym

variable {k : Type*} [CommRing k]
variable {W : Type*} [AddCommGroup W] [Module k W] {𝒲 : ℤ → Submodule k W} [Decomposition 𝒲]
variable {M : Type*} [AddCommGroup M] [Module k M] {ℳ : ℤ → Submodule k M} [Decomposition ℳ]

/-- The convolution powers are natural for the maps of coalgebras which are compatible with the
counits. -/
theorem convPow_apply_of_comul {P : Type*} [AddCommGroup P] [Module k P] {𝒰 : ℤ → Submodule k P}
    {Φ : GSym 𝒲 →ₗ[k] GSym ℳ} (hΦε : ∀ c, counit ℳ (Φ c) = counit 𝒲 c)
    (hΦ : ∀ c, comul (Φ c) = TensorProduct.map Φ Φ (comul c)) (f : GSym ℳ →ₗ[k] GSym 𝒰) (j : ℕ)
    (c : GSym 𝒲) : convPow f j (Φ c) = convPow (f ∘ₗ Φ) j c := by
  induction j generalizing c with
  | zero => exact congrArg (algebraMap k (GSym 𝒰)) (hΦε c)
  | succ j ih =>
    have h : TensorProduct.map f (convPow f j) ∘ₗ TensorProduct.map Φ Φ =
        TensorProduct.map (f ∘ₗ Φ) (convPow (f ∘ₗ Φ) j) := TensorProduct.ext' fun u v ↦ by
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, ih]
    change LinearMap.mul' k (GSym 𝒰) (TensorProduct.map f (convPow f j) (comul (Φ c))) =
      LinearMap.mul' k (GSym 𝒰) (TensorProduct.map (f ∘ₗ Φ) (convPow (f ∘ₗ Φ) j) (comul c))
    rw [hΦ, ← h, LinearMap.comp_apply]

/-- Every element is a sum of words with at most `m` letters, for some `m`. -/
theorem exists_mem_arLE (c : GSym 𝒲) : ∃ m, c ∈ arLE 𝒲 m := by
  have hm : Monotone (arLE 𝒲) := monotone_nat_of_le_succ arLE_le_arLE_succ
  induction c using Decomposition.inductionOn (ar 𝒲) with
  | zero => exact ⟨0, zero_mem _⟩
  | homogeneous c => exact ⟨_, ar_le_arLE le_rfl c.2⟩
  | add c c' h h' =>
    obtain ⟨m, h⟩ := h
    obtain ⟨m', h'⟩ := h'
    exact ⟨max m m', add_mem (hm (le_max_left m m') h) (hm (le_max_right m m') h')⟩

variable [Algebra ℚ k]

/-- The coalgebra map of the projection to the letters is the identity. -/
theorem expo_letter (c : GSym 𝒲) : expo (ℳ := 𝒲) (letter 𝒲) c = c :=
  (expo_comp_letter (LinearMap.id : W →ₗ[k] W) (fun _ _ hx ↦ hx) c).trans
    (map_id_apply _ (fun _ ↦ rfl) c)

/-- **A map of graded-symmetric coalgebras is determined by its part with values in the letters.**
Let `Φ` be a linear map which is compatible with the coproducts and the counits and maps `1` to `1`.
Then `Φ` is the coalgebra map `expo F` of its part `F` with values in the letters. -/
theorem eq_expo_of_comul {Φ : GSym 𝒲 →ₗ[k] GSym ℳ} (one : Φ 1 = 1)
    (hΦε : ∀ c, counit ℳ (Φ c) = counit 𝒲 c)
    (hΦ : ∀ c, comul (Φ c) = TensorProduct.map Φ Φ (comul c)) :
    expo (ℳ := ℳ) (letter ℳ ∘ₗ Φ) = Φ := by
  have hF1 : (letter ℳ ∘ₗ Φ) 1 = 0 := by rw [LinearMap.comp_apply, one, letter_one]
  refine hom_ext_ar fun n c hc ↦ ?_
  obtain ⟨m, hm⟩ := exists_mem_arLE (Φ c)
  have h : expo (ℳ := ℳ) (letter ℳ) (Φ c) = ∑ j ∈ Finset.range (max n m + 1),
      algebraMap ℚ k (1 / (j.factorial : ℚ)) • convPow (ι ℳ ∘ₗ letter ℳ) j (Φ c) :=
    expo_apply_of_mem_arLE letter_one (by omega) hm
  rw [← expo_letter (Φ c), h, expo_apply_of_mem hF1 (N := max n m + 1) (by omega) hc]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [convPow_apply_of_comul hΦε hΦ]; rfl

omit [Decomposition ℳ] in
/-- The coalgebra map of `F` on a word with two letters. -/
theorem expo_ι_mul_ι {F : GSym 𝒲 →ₗ[k] M} (hF : IsHomog (gr 𝒲) ℳ 0 F) (hF1 : F 1 = 0) (x y : W) :
    expo (ℳ := ℳ) F (ι 𝒲 x * ι 𝒲 y) =
      ι ℳ (F (ι 𝒲 x * ι 𝒲 y)) + ι ℳ (F (ι 𝒲 x)) * ι ℳ (F (ι 𝒲 y)) := by
  rw [expo_ι_mul hF hF1, ins, LinearMap.comp_apply, comul_ι_eq, map_add,
    TensorProduct.lift.tmul, TensorProduct.lift.tmul]
  simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, mulι_apply, GSym.curry_apply, mul_one,
    expo_one hF1, expo_ι hF hF1]

end GSym

/-! ### Brackets with an anchor -/

section Brackets

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {𝓦 : GrModule (Cdga.ofComm k A) W}

omit [IsScalarTower k A W] in
/-- A map which is linear over `A` in the first letter of each word is linear over `A` in every
letter. -/
theorem IsLin.map_mul_smul_mul {N : Type*} [AddCommGroup N] [Module k N] [Module A N]
    {F : GSym 𝓦.gr →ₗ[k] N} (hF : IsLin 𝓦 0 F) (a : A) (x : W) (c c' : GSym 𝓦.gr) :
    F (c * (ι 𝓦.gr (a • x) * c')) = a • F (c * (ι 𝓦.gr x * c')) := by
  induction x using Decomposition.inductionOn 𝓦.gr with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, add_mul, mul_add, hx, hy]
  | @homogeneous j x =>
    have hax : a • (x : W) ∈ 𝓦.gr j := by
      simpa only [zero_add] using 𝓦.smul_mem (Cdga.mem_ofComm_gr_zero a) x.2
    induction c using Decomposition.inductionOn (GSym.gr 𝓦.gr) with
    | zero => simp
    | add c d hc hd => simp only [add_mul, map_add, smul_add, hc, hd]
    | @homogeneous i c =>
      rw [← mul_assoc, ← mul_assoc, gr_mul_comm c.2 (ι_mem_gr hax), gr_mul_comm c.2 (ι_mem_gr x.2),
        smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc, map_units_smul, map_units_smul,
        hF.map_smul_mul, smul_comm a]

/-- **The laws of symmetric brackets with an anchor.** The map `q` contains the brackets: its
restriction to the words with `n` letters is a graded-symmetric operation `β_n` with `n` inputs. The
map `ρ` is the anchor. It is `A`-linear by its type, and it is defined on the whole module. For a
module in negative degrees the pairs `(q, ρ)` with these laws are the `L∞`-algebroids
(`HolFol.LInfAlgebroid.equivSymmetric`). -/
structure SymmetricAlgebroidLaw (q : GSym 𝓦.gr →ₗ[k] W) (ρ : W →ₗ[A] Derivation k A A) : Prop where
  /-- The brackets have degree one. -/
  isHomog_q : IsHomog (GSym.gr 𝓦.gr) 𝓦.gr 1 q
  /-- There is no bracket without inputs. -/
  q_one : q 1 = 0
  /-- The coderivation of the brackets has square zero. -/
  coder_coder : ∀ c, coder q (coder q c) = 0
  /-- The anchor is zero in all degrees different from `-1`. -/
  anchor_eq_zero : ∀ i ≠ -1, ∀ x ∈ 𝓦.gr i, ρ x = 0
  /-- The anchor annihilates the values of the unary bracket. -/
  anchor_q_ι : ∀ x, ρ (q (ι 𝓦.gr x)) = 0
  /-- The anchor preserves the binary bracket. -/
  anchor_bracket : ∀ x y, ρ (q (ι 𝓦.gr x * ι 𝓦.gr y)) = ⁅ρ x, ρ y⁆
  /-- The Leibniz rule for the binary bracket. -/
  bracket_smul : ∀ (a : A) (x y : W),
    q (ι 𝓦.gr x * ι 𝓦.gr (a • y)) = a • q (ι 𝓦.gr x * ι 𝓦.gr y) + ρ x a • y
  /-- The brackets with a number `n + 1 ≠ 2` of inputs are linear over `A`. By symmetry it is enough
  to require this for the first input. -/
  smul : ∀ n ≠ 1, ∀ c ∈ ar 𝓦.gr n, ∀ (a : A) (x : W),
    q (ι 𝓦.gr (a • x) * c) = a • q (ι 𝓦.gr x * c)

/-- The Chevalley–Eilenberg differential of the functions for an anchor `ρ`. Its value on one letter
`x` is `ρ x a`, and its values on the words whose number of letters is not one are zero. -/
noncomputable def anchorFun (𝓦 : GrModule (Cdga.ofComm k A) W) (ρ : W →ₗ[A] Derivation k A A) :
    A →ₗ[k] GSym 𝓦.gr →ₗ[k] A :=
  LinearMap.mk₂ k (fun a c ↦ ρ (letter 𝓦.gr c) a) (fun _ _ _ ↦ map_add _ _ _)
    (fun r a c ↦ (ρ (letter 𝓦.gr c)).map_smul r a)
    (fun _ _ _ ↦ by rw [map_add, map_add, _root_.add_apply])
    fun r a c ↦ by
      rw [map_smul, ← algebraMap_smul A r (letter 𝓦.gr c), map_smul, _root_.smul_apply,
        algebraMap_smul]

/-- The differential of a function `a` only depends on the part with one letter. -/
theorem anchorFun_apply (ρ : W →ₗ[A] Derivation k A A) (a : A) (c : GSym 𝓦.gr) :
    anchorFun 𝓦 ρ a c = ρ (letter 𝓦.gr c) a := rfl

/-- The differential of a function on a word which starts with the letter `x`. It is zero if there
are more letters. -/
theorem anchorFun_ι_mul (ρ : W →ₗ[A] Derivation k A A) (a : A) (x : W) (c : GSym 𝓦.gr) :
    anchorFun 𝓦 ρ a (ι 𝓦.gr x * c) = counit 𝓦.gr c • ρ x a := by
  rw [anchorFun_apply, letter_ι_mul, ← algebraMap_smul A (counit 𝓦.gr c) x, map_smul,
    _root_.smul_apply, algebraMap_smul]

/-- The differential of a function has degree one, because the anchor is zero in all degrees
different from `-1`. -/
theorem isHomog_anchorFun {ρ : W →ₗ[A] Derivation k A A} (hρ : ∀ i ≠ -1, ∀ x ∈ 𝓦.gr i, ρ x = 0)
    (a : A) : IsHomog (GSym.gr 𝓦.gr) (Cdga.ofComm k A).gr 1 (anchorFun 𝓦 ρ a) := fun i c hc ↦ by
  have h : letter 𝓦.gr c ∈ 𝓦.gr i := by simpa only [add_zero] using isHomog_letter i c hc
  refine Cdga.mem_ofComm_gr.2 (or_iff_not_imp_left.2 fun hi ↦ ?_)
  rw [anchorFun_apply, hρ i (by lia) _ h]
  rfl

/-- The sum over the coproduct in which the anchor is applied twice is the negative of a commutator
of anchors. -/
theorem ins_anchorFun {ρ : W →ₗ[A] Derivation k A A} (hρ : ∀ i ≠ -1, ∀ x ∈ 𝓦.gr i, ρ x = 0)
    (a : A) {i : ℤ} {x : W} (hx : x ∈ 𝓦.gr i) (c : GSym 𝓦.gr) :
    ins (anchorFun 𝓦 ρ a) (anchorFun 𝓦 ρ) (ι 𝓦.gr x * c) = -⁅ρ x, ρ (letter 𝓦.gr c)⁆ a := by
  have h₁ : ins (GSym.curry (anchorFun 𝓦 ρ a) x) (anchorFun 𝓦 ρ) c =
      ρ (letter 𝓦.gr c) (ρ x a) := by
    have h : TensorProduct.lift (anchorFun 𝓦 ρ ∘ₗ GSym.curry (anchorFun 𝓦 ρ a) x) =
        anchorFun 𝓦 ρ (ρ x a) ∘ₗ (TensorProduct.lid k _).toLinearMap ∘ₗ
          LinearMap.rTensor (GSym 𝓦.gr) (counit 𝓦.gr) :=
      TensorProduct.ext' fun u v ↦ by
        simp only [TensorProduct.lift.tmul, LinearMap.comp_apply, GSym.curry_apply,
          anchorFun_ι_mul, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
          TensorProduct.lid_tmul, map_smul, LinearMap.smul_apply]
    exact (LinearMap.congr_fun h (comul c)).trans (congrArg (anchorFun 𝓦 ρ (ρ x a)) (lid_comul c))
  have h₂ : ins (anchorFun 𝓦 ρ a) ((anchorFun 𝓦 ρ).compl₂ (mulι x) ∘ₗ
      sg (Cdga.ofComm k A).gr i) c = ρ x (ρ (letter 𝓦.gr c) a) := by
    have h : TensorProduct.lift (((anchorFun 𝓦 ρ).compl₂ (mulι x) ∘ₗ
        sg (Cdga.ofComm k A).gr i) ∘ₗ anchorFun 𝓦 ρ a) =
        (ρ x).toLinearMap ∘ₗ anchorFun 𝓦 ρ a ∘ₗ (TensorProduct.rid k _).toLinearMap ∘ₗ
          LinearMap.lTensor (GSym 𝓦.gr) (counit 𝓦.gr) :=
      TensorProduct.ext' fun u v ↦ by
        have e : sg (Cdga.ofComm k A).gr i (anchorFun 𝓦 ρ a u) = anchorFun 𝓦 ρ a u := by
          rw [sg_apply (Cdga.mem_ofComm_gr_zero _), mul_zero, Int.negOnePow_zero, one_smul]
        simp only [TensorProduct.lift.tmul, LinearMap.comp_apply, e, LinearMap.compl₂_apply,
          mulι_apply, anchorFun_ι_mul, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
          TensorProduct.rid_tmul, map_smul]
        rfl
    exact (LinearMap.congr_fun h (comul c)).trans
      (congrArg (fun c ↦ ρ x (anchorFun 𝓦 ρ a c)) (rid_comul c))
  rw [ins_ι_mul (isHomog_anchorFun hρ a) _ hx, h₁, h₂, Derivation.commutator_apply, neg_sub]
  by_cases hi : i = -1
  · rw [hi, one_mul, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul,
      sub_eq_add_neg]
  · rw [hρ i hi x hx]
    simp

namespace SymmetricAlgebroidLaw

variable {q : GSym 𝓦.gr →ₗ[k] W} {ρ : W →ₗ[A] Derivation k A A}

/-- In negative degrees the anchor annihilates the values of the brackets with three or more inputs,
because these values have degree at most `-2`. -/
theorem anchor_higher (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥) (h : SymmetricAlgebroidLaw q ρ) (n : ℕ)
    (hn : 3 ≤ n) (c : GSym 𝓦.gr) (hc : c ∈ ar 𝓦.gr n) : ρ (q c) = 0 := by
  have key : ar 𝓦.gr n ≤ LinearMap.ker (ρ.restrictScalars k ∘ₗ q) :=
    Submodule.span_le.2 fun c ⟨l, hl, hl'⟩ ↦ by
      have hl' : l.length = n := by simpa using hl'
      rcases eq_zero_or_sum_le_of_word neg hl with rfl | h'
      · exact zero_mem _
      · have hc : c ∈ GSym.gr 𝓦.gr (l.map fun i ↦ i).sum := hl.mem_wt fun i ↦ i
        rw [List.map_id'] at hc
        exact h.anchor_eq_zero (l.sum + 1) (by lia) _ (h.isHomog_q _ c hc)
  exact key hc

/-- If the anchor annihilates the values of the brackets with three or more inputs, then it is
compatible with all brackets. -/
theorem anchor_q (h : SymmetricAlgebroidLaw q ρ)
    (h₃ : ∀ n, 3 ≤ n → ∀ c ∈ ar 𝓦.gr n, ρ (q c) = 0) (x : W) (c : GSym 𝓦.gr) :
    ρ (q (ι 𝓦.gr x * c)) = ⁅ρ x, ρ (letter 𝓦.gr c)⁆ := by
  have e : ∀ y : W, ρ (q (ι 𝓦.gr x * ι 𝓦.gr y)) = ⁅ρ x, ρ (letter 𝓦.gr (ι 𝓦.gr y))⁆ := fun y ↦ by
    rw [letter_ι, h.anchor_bracket]
  refine LinearMap.congr_fun (f := ρ.restrictScalars k ∘ₗ q ∘ₗ mulι x)
    (g := (LieAlgebra.ad k (Derivation k A A) (ρ x)) ∘ₗ ρ.restrictScalars k ∘ₗ letter 𝓦.gr)
      (hom_ext_ar fun n c hc ↦ ?_) c
  change ρ (q (ι 𝓦.gr x * c)) = ⁅ρ x, ρ (letter 𝓦.gr c)⁆
  rcases Nat.lt_trichotomy n 1 with hn | rfl | hn
  · obtain rfl : n = 0 := by omega
    have e₀ : q (ι 𝓦.gr x * c) = algebraMap k A (counit 𝓦.gr c) • q (ι 𝓦.gr x) := by
      conv_lhs => rw [eq_counit_smul_one hc]
      rw [mul_smul_comm, mul_one, map_smul, algebraMap_smul]
    rw [letter_eq_zero zero_ne_one hc, map_zero, lie_zero, e₀, map_smul, h.anchor_q_ι, smul_zero]
  · rw [eq_ι_letter_of_mem_ar_one hc, e]
  · rw [letter_eq_zero (by omega) hc, map_zero, lie_zero]
    exact h₃ (n + 1) (by omega) _ (ι_mul_mem_ar_succ x hc)

/-- The Leibniz rule for a word of any length. -/
theorem leibniz (h : SymmetricAlgebroidLaw q ρ) (a : A) {j : ℤ} {x : W} (hx : x ∈ 𝓦.gr j)
    (c : GSym 𝓦.gr) : q (ι 𝓦.gr (a • x) * c) =
      a • q (ι 𝓦.gr x * c) + ρ (letter 𝓦.gr (sg (GSym.gr 𝓦.gr) j c)) a • x := by
  let L : W →ₗ[k] W := Algebra.lsmul k k W a
  let R : GSym 𝓦.gr →ₗ[k] W := (LinearMap.toSpanSingleton A W x).restrictScalars k ∘ₗ
    anchorFun 𝓦 ρ a ∘ₗ sg (GSym.gr 𝓦.gr) j
  refine LinearMap.congr_fun (f := q ∘ₗ mulι (a • x)) (g := L ∘ₗ q ∘ₗ mulι x + R)
    (hom_ext_ar fun n c hc ↦ ?_) c
  change q (ι 𝓦.gr (a • x) * c) =
      a • q (ι 𝓦.gr x * c) + ρ (letter 𝓦.gr (sg (GSym.gr 𝓦.gr) j c)) a • x
  by_cases hn : n = 1
  · subst hn
    rw [eq_ι_letter_of_mem_ar_one hc]
    induction letter 𝓦.gr c using Decomposition.inductionOn 𝓦.gr with
    | zero => simp
    | add y z hy hz =>
      simp only [map_add, mul_add, _root_.add_apply, add_smul, smul_add, hy, hz]
      abel
    | @homogeneous m y =>
      have hax : a • x ∈ 𝓦.gr j := by
        simpa only [zero_add] using 𝓦.smul_mem (Cdga.mem_ofComm_gr_zero a) hx
      rw [ι_mul_ι hax y.2, ι_mul_ι hx y.2, map_units_smul, map_units_smul, h.bracket_smul,
        sg_apply (ι_mem_gr y.2), map_units_smul, letter_ι, smul_add, smul_comm a]
      congr 1
      rcases Int.units_eq_one_or (j * m).negOnePow with e | e
      · simp only [e, one_smul]
      · simp only [e, Units.neg_smul, one_smul, map_neg, _root_.neg_apply, neg_smul]
  · rw [letter_eq_zero hn (sg_mem_ar hc j), map_zero, h.smul n hn c hc]
    simp

/-- The `L∞`-algebroid which is given by symmetric brackets and an anchor. The module can have
elements in all degrees. It is assumed that the anchor annihilates the values of the brackets with
three or more inputs. -/
noncomputable def toLInfAlgebroidOfHigher (h : SymmetricAlgebroidLaw q ρ)
    (h₃ : ∀ n, 3 ≤ n → ∀ c ∈ ar 𝓦.gr n, ρ (q c) = 0) : LInfAlgebroid 𝓦 where
  q := q
  Q := anchorFun 𝓦 ρ
  isHomog_q := h.isHomog_q
  q_one := h.q_one
  isHomog_Q {i a} ha := by
    rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
    · rw [zero_add]
      exact isHomog_anchorFun h.anchor_eq_zero a
    · rw [map_zero]
      exact fun _ _ _ ↦ zero_mem _
  Q_one a := by
    rw [anchorFun_apply, letter_one, map_zero]
    rfl
  Q_mul {i j a b} ha hb c := by
    rw [anchorFun_apply, anchorFun_apply, anchorFun_apply, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, add_comm]
    rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
    · rcases Cdga.mem_ofComm_gr.1 hb with rfl | rfl
      · rw [zero_mul, Int.negOnePow_zero, one_smul, one_smul]
      · simp
    · simp
  isLin_Q {j b} _ i a ha x c := by
    rw [anchorFun_ι_mul, anchorFun_ι_mul, map_smul, _root_.smul_apply, smul_comm a]
    rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
    · rw [mul_zero, Int.negOnePow_zero, one_smul]
    · simp
  leibniz {i j a x} ha hx c := by
    rw [h.leibniz a hx, anchorFun_apply]
    rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
    · rw [Int.negOnePow_zero, one_smul]
    · simp
  Q_Q {i a} ha c := by
    have key : ins (anchorFun 𝓦 ρ a) (anchorFun 𝓦 ρ) c + anchorFun 𝓦 ρ a (coder q c) = 0 := by
      refine LinearMap.congr_fun (f := ins (anchorFun 𝓦 ρ a) (anchorFun 𝓦 ρ) +
        anchorFun 𝓦 ρ a ∘ₗ coder q) (g := 0) (hom_ext ?_ fun i x hx c _ ↦ ?_) c
      · rw [LinearMap.add_apply, ins_one, LinearMap.comp_apply, coder_one, h.q_one, map_zero,
          map_zero, anchorFun_apply, letter_one, map_zero]
        simp
      · rw [LinearMap.add_apply, LinearMap.comp_apply, ins_anchorFun h.anchor_eq_zero a hx,
          anchorFun_apply, letter_coder, h.anchor_q h₃, neg_add_cancel, LinearMap.zero_apply]
    rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
    · rw [Int.negOnePow_zero, one_smul, key]
    · have e : anchorFun 𝓦 ρ 0 (coder q c) = 0 := by
        rw [map_zero, LinearMap.zero_apply]
      rw [e] at key
      rw [e, smul_zero, key]
  jacobi c := by rw [← letter_coder, h.coder_coder, map_zero]

/-- The brackets of this `L∞`-algebroid are the given ones. -/
theorem toLInfAlgebroidOfHigher_q (h : SymmetricAlgebroidLaw q ρ)
    (h₃ : ∀ n, 3 ≤ n → ∀ c ∈ ar 𝓦.gr n, ρ (q c) = 0) : (h.toLInfAlgebroidOfHigher h₃).q = q := rfl

/-- The anchor of this `L∞`-algebroid is the given one. -/
theorem anchor_toLInfAlgebroidOfHigher (h : SymmetricAlgebroidLaw q ρ)
    (h₃ : ∀ n, 3 ≤ n → ∀ c ∈ ar 𝓦.gr n, ρ (q c) = 0) :
    (h.toLInfAlgebroidOfHigher h₃).anchor = ρ :=
  LinearMap.ext fun x ↦ Derivation.ext fun a ↦ congrArg (fun y ↦ ρ y a) (letter_ι x)

/-- This `L∞`-algebroid has no higher anchors. -/
theorem strictAnchor_toLInfAlgebroidOfHigher (h : SymmetricAlgebroidLaw q ρ)
    (h₃ : ∀ n, 3 ≤ n → ∀ c ∈ ar 𝓦.gr n, ρ (q c) = 0) :
    (h.toLInfAlgebroidOfHigher h₃).StrictAnchor := fun a x y c ↦
  (anchorFun_ι_mul ρ a x _).trans (by rw [counit_ι_mul, zero_smul])

/-- The `L∞`-algebroid which is given by symmetric brackets and an anchor on a module in negative
degrees. -/
noncomputable def toLInfAlgebroid (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥) (h : SymmetricAlgebroidLaw q ρ) :
    LInfAlgebroid 𝓦 :=
  h.toLInfAlgebroidOfHigher (h.anchor_higher neg)

/-- The brackets of the constructed `L∞`-algebroid are the given ones. -/
theorem toLInfAlgebroid_q (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥) (h : SymmetricAlgebroidLaw q ρ) :
    (h.toLInfAlgebroid neg).q = q := rfl

/-- The anchor of the constructed `L∞`-algebroid is the given one. -/
theorem anchor_toLInfAlgebroid (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥) (h : SymmetricAlgebroidLaw q ρ) :
    (h.toLInfAlgebroid neg).anchor = ρ :=
  h.anchor_toLInfAlgebroidOfHigher (h.anchor_higher neg)

end SymmetricAlgebroidLaw

/-- If there are no higher anchors, then the anchor annihilates the values of the brackets with
three or more inputs. -/
theorem PreLInfAlgebroid.StrictAnchor.anchor_higher {s : PreLInfAlgebroid 𝓦} (hs : s.StrictAnchor)
    (n : ℕ) (hn : 3 ≤ n) (c : GSym 𝓦.gr) (hc : c ∈ ar 𝓦.gr n) : s.anchor (s.q c) = 0 := by
  have key : ar 𝓦.gr n ≤ LinearMap.ker (s.anchor.restrictScalars k ∘ₗ s.q) :=
    Submodule.span_le.2 fun c ⟨l, hl, hl'⟩ ↦ by
      have hl' : l.length = n := by simpa using hl'
      cases hl with
      | one =>
        rw [List.length_nil] at hl'
        omega
      | @cons i x hx l c hc =>
        rw [List.length_cons] at hl'
        have hc' : c ∈ ar 𝓦.gr l.length := Submodule.subset_span ⟨l, hc, by simp⟩
        refine (hs.anchor_q x c).trans ?_
        rw [letter_eq_zero (by omega) hc', map_zero, lie_zero]
  exact key hc

namespace LInfAlgebroid

/-- The brackets and the anchor of an `L∞`-algebroid without higher anchors satisfy the laws of
symmetric brackets with an anchor. -/
theorem symmetricAlgebroidLaw_of_strictAnchor {s : LInfAlgebroid 𝓦} (hs : s.StrictAnchor) :
    SymmetricAlgebroidLaw s.q s.anchor where
  isHomog_q := s.isHomog_q
  q_one := s.q_one
  coder_coder := s.coder_coder
  anchor_eq_zero _ hi _ hx := s.anchor_eq_zero_of_ne hi hx
  anchor_q_ι := hs.anchor_q_ι
  anchor_bracket := hs.anchor_bracket
  bracket_smul a x y := by
    induction x using Decomposition.inductionOn 𝓦.gr with
    | zero => simp
    | add x x' hx hx' =>
      simp only [map_add, add_mul, _root_.add_apply, add_smul, smul_add, hx, hx']
      abel
    | @homogeneous i x =>
      induction y using Decomposition.inductionOn 𝓦.gr with
      | zero => simp
      | add y y' hy hy' =>
        simp only [map_add, mul_add, smul_add, hy, hy']
        abel
      | @homogeneous j y =>
        have hay : a • (y : W) ∈ 𝓦.gr j := by
          simpa only [zero_add] using 𝓦.smul_mem (Cdga.mem_ofComm_gr_zero a) y.2
        have h := s.leibniz (Cdga.mem_ofComm_gr_zero a) y.2 (ι 𝓦.gr (x : W))
        rw [Int.negOnePow_zero, one_smul, sg_apply (ι_mem_gr x.2), map_units_smul] at h
        rw [ι_mul_ι x.2 hay, ι_mul_ι x.2 y.2, map_units_smul, map_units_smul, h, smul_add,
          smul_comm a, PreLInfAlgebroid.anchor_apply]
        congr 1
        rw [mul_comm i j]
        rcases Int.units_eq_one_or (j * i).negOnePow with e | e
        · simp only [e, one_smul]
        · simp only [e, Units.neg_smul, one_smul, neg_smul, neg_neg]
  smul n hn c hc a x := by
    induction x using Decomposition.inductionOn 𝓦.gr with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, add_mul, smul_add, hx, hx']
    | @homogeneous j x =>
      have h₀ : (Cdga.ofComm k A).d a = 0 := rfl
      have h := s.leibniz (Cdga.mem_ofComm_gr_zero a) x.2 c
      rwa [hs.Q_apply, h₀, smul_zero, zero_add, letter_eq_zero hn (sg_mem_ar hc j), map_zero,
        map_zero, zero_smul, add_zero, Int.negOnePow_zero, one_smul] at h

/-- The brackets and the anchor of an `L∞`-algebroid in negative degrees satisfy the laws of
symmetric brackets with an anchor. -/
theorem symmetricAlgebroidLaw (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥) (s : LInfAlgebroid 𝓦) :
    SymmetricAlgebroidLaw s.q s.anchor :=
  symmetricAlgebroidLaw_of_strictAnchor (s.strictAnchor_of_neg neg)

omit [IsScalarTower k A W] in
/-- An `L∞`-algebroid without higher anchors is determined by its brackets and its anchor. -/
theorem eq_of_q_of_anchor_of_strictAnchor {s t : LInfAlgebroid 𝓦} (hs : s.StrictAnchor)
    (ht : t.StrictAnchor) (hq : s.q = t.q) (hρ : s.anchor = t.anchor) : s = t := by
  refine eq_of_q_of_Q hq (LinearMap.ext₂ fun a c ↦ ?_)
  rw [hs.Q_apply, ht.Q_apply, ← PreLInfAlgebroid.anchor_apply, ← PreLInfAlgebroid.anchor_apply, hρ]

omit [IsScalarTower k A W] in
/-- An `L∞`-algebroid in negative degrees is determined by its brackets and its anchor. -/
theorem eq_of_q_of_anchor (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥) {s t : LInfAlgebroid 𝓦} (hq : s.q = t.q)
    (hρ : s.anchor = t.anchor) : s = t :=
  eq_of_q_of_anchor_of_strictAnchor (s.strictAnchor_of_neg neg) (t.strictAnchor_of_neg neg) hq hρ

/-- **Symmetric brackets with an anchor are the same as an `L∞`-algebroid.** Let `𝓦` be zero in all
degrees `i ≥ 0`. For symmetric brackets `q` and an anchor `ρ` with the laws there is exactly one
`L∞`-algebroid on `𝓦` with these brackets and this anchor. -/
theorem existsUnique_q_anchor (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥) {q : GSym 𝓦.gr →ₗ[k] W}
    {ρ : W →ₗ[A] Derivation k A A} (h : SymmetricAlgebroidLaw q ρ) :
    ∃! s : LInfAlgebroid 𝓦, s.q = q ∧ s.anchor = ρ :=
  ⟨h.toLInfAlgebroid neg, ⟨rfl, h.anchor_toLInfAlgebroid neg⟩, fun _ ht ↦
    eq_of_q_of_anchor neg ht.1 (ht.2.trans (h.anchor_toLInfAlgebroid neg).symm)⟩

/-- The `L∞`-algebroids on a module in negative degrees correspond to the pairs of symmetric
brackets and an anchor with the laws. -/
noncomputable def equivSymmetric (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥) :
    LInfAlgebroid 𝓦 ≃ {p : (GSym 𝓦.gr →ₗ[k] W) × (W →ₗ[A] Derivation k A A) //
      SymmetricAlgebroidLaw p.1 p.2} where
  toFun s := ⟨(s.q, s.anchor), s.symmetricAlgebroidLaw neg⟩
  invFun p := p.2.toLInfAlgebroid neg
  left_inv s := eq_of_q_of_anchor neg rfl
    ((s.symmetricAlgebroidLaw neg).anchor_toLInfAlgebroid neg)
  right_inv p := Subtype.ext (Prod.ext rfl (p.2.anchor_toLInfAlgebroid neg))

/-- **Symmetric brackets with an anchor on a module in arbitrary degrees.** Let the symmetric
brackets `q` and the anchor `ρ` satisfy the laws, and let `ρ` annihilate the values of the brackets
with three or more inputs. Then there is exactly one `L∞`-algebroid without higher anchors on `𝓦`
with these brackets and this anchor. -/
theorem existsUnique_q_anchor_of_higher {q : GSym 𝓦.gr →ₗ[k] W} {ρ : W →ₗ[A] Derivation k A A}
    (h : SymmetricAlgebroidLaw q ρ) (h₃ : ∀ n, 3 ≤ n → ∀ c ∈ ar 𝓦.gr n, ρ (q c) = 0) :
    ∃! s : LInfAlgebroid 𝓦, s.StrictAnchor ∧ s.q = q ∧ s.anchor = ρ :=
  ⟨h.toLInfAlgebroidOfHigher h₃, ⟨h.strictAnchor_toLInfAlgebroidOfHigher h₃, rfl,
    h.anchor_toLInfAlgebroidOfHigher h₃⟩, fun _ ht ↦ eq_of_q_of_anchor_of_strictAnchor ht.1
      (h.strictAnchor_toLInfAlgebroidOfHigher h₃) ht.2.1
        (ht.2.2.trans (h.anchor_toLInfAlgebroidOfHigher h₃).symm)⟩

/-- The `L∞`-algebroids without higher anchors on a module in arbitrary degrees correspond to the
pairs of symmetric brackets and an anchor with the laws for which the anchor annihilates the values
of the brackets with three or more inputs. -/
noncomputable def equivSymmetricOfHigher :
    {s : LInfAlgebroid 𝓦 // s.StrictAnchor} ≃
      {p : (GSym 𝓦.gr →ₗ[k] W) × (W →ₗ[A] Derivation k A A) //
        SymmetricAlgebroidLaw p.1 p.2 ∧ ∀ n, 3 ≤ n → ∀ c ∈ ar 𝓦.gr n, p.2 (p.1 c) = 0} where
  toFun s := ⟨(s.1.q, s.1.anchor), symmetricAlgebroidLaw_of_strictAnchor s.2, s.2.anchor_higher⟩
  invFun p := ⟨p.2.1.toLInfAlgebroidOfHigher p.2.2,
    p.2.1.strictAnchor_toLInfAlgebroidOfHigher p.2.2⟩
  left_inv s :=
    have h := symmetricAlgebroidLaw_of_strictAnchor s.2
    Subtype.ext <| eq_of_q_of_anchor_of_strictAnchor
      (h.strictAnchor_toLInfAlgebroidOfHigher s.2.anchor_higher) s.2 rfl
        (h.anchor_toLInfAlgebroidOfHigher s.2.anchor_higher)
  right_inv p := Subtype.ext (Prod.ext rfl (p.2.1.anchor_toLInfAlgebroidOfHigher p.2.2))

end LInfAlgebroid

end Brackets

/-! ### Morphisms -/

section Morphisms

variable {k A : Type*} [CommRing k] [Algebra ℚ k] [CommRing A] [Algebra k A]
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W]
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M]
variable {𝓦 : GrModule (Cdga.ofComm k A) W} {𝓜 : GrModule (Cdga.ofComm k A) M}
variable {s : PreLInfAlgebroid 𝓦} {t : PreLInfAlgebroid 𝓜}

variable (s t) in
/-- **The laws of a morphism of coalgebras between `L∞`-algebroids.** The map `Φ` is a morphism of
dg coalgebras of degree zero. It is reduced, that is, it preserves the elements `1` and the counits,
and so it maps words with at least one letter to sums of such words. The Taylor coefficients are the
values of `letter ∘ Φ`. They are multilinear over `A`, and the linear one is compatible with the
anchors. -/
structure SymmetricMorphismLaw (Φ : GSym 𝓦.gr →ₗ[k] GSym 𝓜.gr) : Prop where
  /-- The map sends the empty word to the empty word. -/
  map_one : Φ 1 = 1
  /-- The map is compatible with the counits. -/
  counit_apply : ∀ c, counit 𝓜.gr (Φ c) = counit 𝓦.gr c
  /-- The map is compatible with the coproducts. -/
  comul_apply : ∀ c, comul (Φ c) = TensorProduct.map Φ Φ (comul c)
  /-- The map has degree zero. -/
  isHomog : IsHomog (GSym.gr 𝓦.gr) (GSym.gr 𝓜.gr) 0 Φ
  /-- The map commutes with the coderivations. -/
  coder_apply : ∀ c, coder t.q (Φ c) = Φ (coder s.q c)
  /-- The Taylor coefficients are multilinear over `A`. -/
  isLin : IsLin 𝓦 0 (letter 𝓜.gr ∘ₗ Φ)
  /-- The linear Taylor coefficient is compatible with the anchors. -/
  anchor : ∀ x, t.anchor (letter 𝓜.gr (Φ (ι 𝓦.gr x))) = s.anchor x

omit [Algebra ℚ k] in
/-- If the source lies in negative degrees, then the anchor annihilates the values of the Taylor
coefficients with two or more inputs, because these values have degree at most `-2`. -/
theorem SymmetricMorphismLaw.anchor_higher (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥)
    {Φ : GSym 𝓦.gr →ₗ[k] GSym 𝓜.gr} (h : SymmetricMorphismLaw s t Φ) (n : ℕ) (hn : 2 ≤ n)
    (c : GSym 𝓦.gr) (hc : c ∈ ar 𝓦.gr n) : t.anchor (letter 𝓜.gr (Φ c)) = 0 := by
  have h₀ : IsHomog (GSym.gr 𝓦.gr) 𝓜.gr 0 (letter 𝓜.gr ∘ₗ Φ) := by
    simpa only [add_zero] using isHomog_letter.comp h.isHomog
  refine Derivation.ext fun a ↦ ?_
  have key : ar 𝓦.gr n ≤ LinearMap.ker (t.Q a ∘ₗ ι 𝓜.gr ∘ₗ letter 𝓜.gr ∘ₗ Φ) :=
    Submodule.span_le.2 fun c ⟨l, hl, hl'⟩ ↦ by
      have hl' : l.length = n := by simpa using hl'
      rcases eq_zero_or_sum_le_of_word neg hl with rfl | h'
      · exact zero_mem _
      · have hc : c ∈ GSym.gr 𝓦.gr (l.map fun i ↦ i).sum := hl.mem_wt fun i ↦ i
        rw [List.map_id'] at hc
        exact t.Q_eq_zero_of_ne a (by lia) (ι_mem_gr (h₀ _ c hc))
  exact key hc

namespace LInfHom

/-- The linear Taylor coefficient of an `L∞`-morphism is compatible with the anchors. -/
theorem anchor_linearPart (F : LInfHom s t) (x : W) : t.anchor (F.linearPart x) = s.anchor x :=
  Derivation.ext fun a ↦ by
    rw [PreLInfAlgebroid.anchor_apply, PreLInfAlgebroid.anchor_apply, F.map_Q,
      expo_ι F.isHomog_F F.F_one, linearPart_apply]

/-- The coalgebra map of an `L∞`-morphism satisfies the laws of a morphism of coalgebras. -/
theorem symmetricMorphismLaw (F : LInfHom s t) :
    SymmetricMorphismLaw s t (expo (ℳ := 𝓜.gr) F.F) where
  map_one := expo_one F.F_one
  counit_apply := counit_expo F.isHomog_F F.F_one
  comul_apply := comul_expo F.isHomog_F F.F_one
  isHomog := isHomog_expo F.isHomog_F F.F_one
  coder_apply := F.coder_expo
  isLin := by
    have h : letter 𝓜.gr ∘ₗ expo (ℳ := 𝓜.gr) F.F = F.F :=
      LinearMap.ext (letter_expo F.isHomog_F F.F_one)
    rw [h]
    exact F.isLin_F
  anchor x := by
    rw [letter_expo F.isHomog_F F.F_one]
    exact F.anchor_linearPart x

omit [Algebra ℚ k] in
/-- Let the source and the target have no higher anchors, and let `Φ` be a reduced map between the
coalgebras. Suppose that the linear part of `Φ` is compatible with the anchors, and that the anchor
annihilates the values of the Taylor coefficients with two or more inputs. Then `Φ` is compatible
with the Chevalley–Eilenberg differentials of the functions. -/
theorem Q_eq_of_anchor (hs : s.StrictAnchor) (ht : t.StrictAnchor)
    {Φ : GSym 𝓦.gr →ₗ[k] GSym 𝓜.gr} (h₁ : Φ 1 = 1) (hε : ∀ c, counit 𝓜.gr (Φ c) = counit 𝓦.gr c)
    (h : ∀ x, t.anchor (letter 𝓜.gr (Φ (ι 𝓦.gr x))) = s.anchor x)
    (h₂ : ∀ n, 2 ≤ n → ∀ c ∈ ar 𝓦.gr n, t.anchor (letter 𝓜.gr (Φ c)) = 0) (a : A)
    (c : GSym 𝓦.gr) : s.Q a c = t.Q a (Φ c) := by
  refine LinearMap.congr_fun (f := s.Q a) (g := t.Q a ∘ₗ Φ) (hom_ext_ar fun n c hc ↦ ?_) c
  rw [LinearMap.comp_apply, hs.Q_apply, ht.Q_apply, hε]
  congr 1
  rcases Nat.lt_trichotomy n 1 with hn | rfl | hn
  · obtain rfl : n = 0 := by omega
    have e : letter 𝓜.gr (Φ c) = 0 := by
      rw [eq_counit_smul_one hc, map_smul Φ, h₁, map_smul, letter_one, smul_zero]
    rw [letter_eq_zero zero_ne_one hc, e, map_zero, map_zero, map_zero, map_zero]
  · conv_rhs => rw [eq_ι_letter_of_mem_ar_one hc]
    exact (congrArg (fun D : Derivation k A A ↦ D a) (h (letter 𝓦.gr c))).symm
  · rw [letter_eq_zero (by omega) hc, map_zero, map_zero]
    exact (congrArg (fun D : Derivation k A A ↦ D a) (h₂ n hn c hc)).symm

/-- The `L∞`-morphism which is given by a morphism of coalgebras between two structures without
higher anchors. The modules can have elements in all degrees. It is assumed that the anchor
annihilates the values of the Taylor coefficients with two or more inputs. -/
noncomputable def ofSymmetricOfHigher (hs : s.StrictAnchor) (ht : t.StrictAnchor)
    {Φ : GSym 𝓦.gr →ₗ[k] GSym 𝓜.gr} (h : SymmetricMorphismLaw s t Φ)
    (h₂ : ∀ n, 2 ≤ n → ∀ c ∈ ar 𝓦.gr n, t.anchor (letter 𝓜.gr (Φ c)) = 0) : LInfHom s t :=
  have hΦ := eq_expo_of_comul h.map_one h.counit_apply h.comul_apply
  { F := letter 𝓜.gr ∘ₗ Φ
    F_one := by rw [LinearMap.comp_apply, h.map_one, letter_one]
    isHomog_F := by simpa only [add_zero] using isHomog_letter.comp h.isHomog
    isLin_F := h.isLin
    map_q c := by
      rw [hΦ, LinearMap.comp_apply, ← h.coder_apply, letter_coder]
    map_Q a c := by
      rw [hΦ]
      exact Q_eq_of_anchor hs ht h.map_one h.counit_apply h.anchor h₂ a c }

/-- The coalgebra map of this `L∞`-morphism is the given morphism of coalgebras. -/
theorem expo_ofSymmetricOfHigher (hs : s.StrictAnchor) (ht : t.StrictAnchor)
    {Φ : GSym 𝓦.gr →ₗ[k] GSym 𝓜.gr} (h : SymmetricMorphismLaw s t Φ)
    (h₂ : ∀ n, 2 ≤ n → ∀ c ∈ ar 𝓦.gr n, t.anchor (letter 𝓜.gr (Φ c)) = 0) :
    expo (ofSymmetricOfHigher hs ht h h₂).F = Φ :=
  eq_expo_of_comul h.map_one h.counit_apply h.comul_apply

/-- The `L∞`-morphism which is given by a morphism of coalgebras, for a source in negative
degrees. -/
noncomputable def ofSymmetric (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥) (ht : t.StrictAnchor)
    {Φ : GSym 𝓦.gr →ₗ[k] GSym 𝓜.gr} (h : SymmetricMorphismLaw s t Φ) : LInfHom s t :=
  ofSymmetricOfHigher (s.strictAnchor_of_neg neg) ht h (h.anchor_higher neg)

/-- The coalgebra map of the `L∞`-morphism which is given by a morphism `Φ` of coalgebras is `Φ`. -/
theorem expo_ofSymmetric (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥) (ht : t.StrictAnchor)
    {Φ : GSym 𝓦.gr →ₗ[k] GSym 𝓜.gr} (h : SymmetricMorphismLaw s t Φ) :
    expo (ofSymmetric neg ht h).F = Φ :=
  expo_ofSymmetricOfHigher (s.strictAnchor_of_neg neg) ht h (h.anchor_higher neg)

/-- An `L∞`-morphism is determined by its coalgebra map. -/
theorem eq_of_expo_eq {F G : LInfHom s t} (h : expo (ℳ := 𝓜.gr) F.F = expo G.F) : F = G :=
  LInfHom.ext <| LinearMap.ext fun c ↦ by
    rw [← letter_expo F.isHomog_F F.F_one c, h, letter_expo G.isHomog_F G.F_one]

/-- **`L∞`-morphisms are the same as morphisms of coalgebras.** Let the source lie in negative
degrees, and let the target have no higher anchors. Every reduced morphism `Φ` of dg coalgebras of
degree zero with multilinear Taylor coefficients which is compatible with the anchors is the
coalgebra map of exactly one `L∞`-morphism. -/
theorem existsUnique_expo_eq (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥) (ht : t.StrictAnchor)
    {Φ : GSym 𝓦.gr →ₗ[k] GSym 𝓜.gr} (h : SymmetricMorphismLaw s t Φ) :
    ∃! F : LInfHom s t, expo F.F = Φ :=
  ⟨ofSymmetric neg ht h, expo_ofSymmetric neg ht h, fun _ hG ↦
    eq_of_expo_eq (hG.trans (expo_ofSymmetric neg ht h).symm)⟩

variable (s) in
/-- The `L∞`-morphisms from a structure in negative degrees to a structure without higher anchors
correspond to the morphisms of coalgebras with the laws. -/
noncomputable def equivSymmetric (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥) (ht : t.StrictAnchor) :
    LInfHom s t ≃ {Φ : GSym 𝓦.gr →ₗ[k] GSym 𝓜.gr // SymmetricMorphismLaw s t Φ} where
  toFun F := ⟨expo F.F, F.symmetricMorphismLaw⟩
  invFun Φ := ofSymmetric neg ht Φ.2
  left_inv F := eq_of_expo_eq (expo_ofSymmetric neg ht F.symmetricMorphismLaw)
  right_inv Φ := Subtype.ext (expo_ofSymmetric neg ht Φ.2)

/-- The anchor annihilates the values of the Taylor coefficients with two or more inputs, if the
source and the target have no higher anchors. -/
theorem anchor_higher (F : LInfHom s t) (hs : s.StrictAnchor) (ht : t.StrictAnchor) (n : ℕ)
    (hn : 2 ≤ n) (c : GSym 𝓦.gr) (hc : c ∈ ar 𝓦.gr n) : t.anchor (F.F c) = 0 :=
  Derivation.ext fun a ↦ by
    have h := F.map_Q a c
    have h₀ : (Cdga.ofComm k A).d a = 0 := rfl
    rw [hs.Q_apply, ht.Q_apply, letter_expo F.isHomog_F F.F_one, letter_eq_zero (by omega) hc,
      map_zero, map_zero, h₀, smul_zero, smul_zero, zero_add, zero_add] at h
    exact h.symm

/-- **Morphisms of coalgebras between modules in arbitrary degrees.** Let the source and the target
have no higher anchors. Let `Φ` be a reduced morphism of dg coalgebras of degree zero with
multilinear Taylor coefficients. Suppose that the linear Taylor coefficient is compatible with the
anchors, and that the anchor annihilates the values of the other Taylor coefficients. Then `Φ` is
the coalgebra map of exactly one `L∞`-morphism. -/
theorem existsUnique_expo_eq_of_higher (hs : s.StrictAnchor) (ht : t.StrictAnchor)
    {Φ : GSym 𝓦.gr →ₗ[k] GSym 𝓜.gr} (h : SymmetricMorphismLaw s t Φ)
    (h₂ : ∀ n, 2 ≤ n → ∀ c ∈ ar 𝓦.gr n, t.anchor (letter 𝓜.gr (Φ c)) = 0) :
    ∃! F : LInfHom s t, expo F.F = Φ :=
  ⟨ofSymmetricOfHigher hs ht h h₂, expo_ofSymmetricOfHigher hs ht h h₂, fun _ hG ↦
    eq_of_expo_eq (hG.trans (expo_ofSymmetricOfHigher hs ht h h₂).symm)⟩

/-- The `L∞`-morphisms between two structures without higher anchors correspond to the morphisms of
coalgebras with the laws for which the anchor annihilates the values of the Taylor coefficients with
two or more inputs. -/
noncomputable def equivSymmetricOfHigher (hs : s.StrictAnchor) (ht : t.StrictAnchor) :
    LInfHom s t ≃ {Φ : GSym 𝓦.gr →ₗ[k] GSym 𝓜.gr // SymmetricMorphismLaw s t Φ ∧
      ∀ n, 2 ≤ n → ∀ c ∈ ar 𝓦.gr n, t.anchor (letter 𝓜.gr (Φ c)) = 0} where
  toFun F := ⟨expo F.F, F.symmetricMorphismLaw, fun n hn c hc ↦ by
    rw [letter_expo F.isHomog_F F.F_one]
    exact F.anchor_higher hs ht n hn c hc⟩
  invFun Φ := ofSymmetricOfHigher hs ht Φ.2.1 Φ.2.2
  left_inv F := eq_of_expo_eq (expo_ofSymmetricOfHigher hs ht _ _)
  right_inv Φ := Subtype.ext (expo_ofSymmetricOfHigher hs ht Φ.2.1 Φ.2.2)

end LInfHom

end Morphisms

end HolFol
