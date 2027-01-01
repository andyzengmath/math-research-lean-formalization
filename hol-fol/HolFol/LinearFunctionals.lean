module

public import HolFol.CochainCdga
public import Mathlib.Data.Int.Interval
import HolFol.Derivations
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Generators of the Chevalley–Eilenberg algebra

Let `𝓜` be a graded module over a commutative algebra `A` in degree zero. The simplest cochains on
`𝓜` are the functions, that is, the constant cochains with values in `A`, and the linear
functionals. Here we show that these cochains generate the Chevalley–Eilenberg algebra
`HolFol.CEAlg 𝓜`, if the base ring `k` contains the rational numbers, and if `𝓜` is projective, zero
in all degrees `i ≥ 0`, and finitely generated in each degree. The degrees of `𝓜` can be unbounded
below.

* `HolFol.linearFunctionals 𝓜 n` is the module of the `A`-linear maps `ξ : M → A` which vanish on
  all homogeneous parts of `𝓜` except the part of degree `-n`. The map
  `HolFol.linearCochain 𝓜 n` sends `ξ` to the cochain `ξ ∘ letter` of degree `n`, whose value on a
  single letter `x` is `ξ x` and which vanishes on all other words.
* `HolFol.eq_of_linearFunctionals_eq`: if `𝓜` is projective, then the homogeneous linear functionals
  separate its points. Here `𝓜` can have any rank.
* `HolFol.exists_finite_frame`: if the part of degree `i` of a projective module `𝓜` is finitely
  generated, then it has a finite dual basis, which consists of elements of degree `i` and linear
  functionals of degree `-i`.
* `HolFol.CEAlg.subalgebra_eq_top`: **functions and linear functionals generate the
  Chevalley–Eilenberg algebra.** A subalgebra which contains them is everything.
* `HolFol.CEAlg.algHom_ext`: under the same hypotheses, two homomorphisms from the
  Chevalley–Eilenberg algebra to an arbitrary algebra are equal if they agree on functions and on
  linear functionals. `HolFol.ceCdga_hom_ext_of_linearCochain` is the same statement for
  homomorphisms of dg algebras to a commutative dg algebra.

**The proof.** A nonzero word with `r` letters has degree at most `-r`, so a cochain of degree `n`
vanishes on the words with more than `n` letters (`HolFol.apply_eq_zero_of_mem_ar`), and it is a
finite sum of cochains which are supported on words with a fixed number `ℓ` of letters
(`HolFol.eq_sum_arityPart`). For such a cochain `φ` Euler's formula (`HolFol.smul_eq_sum_cup`)

`ℓ • φ = ∑ ± e^j ∪ (c ↦ φ (e_j * c))`

expresses `ℓ • φ` by products of the linear functionals `e^j` and of the contractions of `φ` with
the elements `e_j` of finite dual bases of the parts of degree `-n, …, -1`. The contractions are
supported on words with `ℓ - 1` letters. So the theorem follows by induction on `ℓ`, because the
rational numbers act on the coefficients.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

/-! ### The number of letters -/

section Arity

variable {k A W : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A} [AddCommGroup W]
  [Module k W] [Module A W] {𝓦 : GrModule 𝓐 W} {n : ℤ} {φ : GSym 𝓦.gr →ₗ[k] A}

/-- Let `𝓐` have no elements of negative degree, and let `𝓦` be zero in all degrees `i ≥ 0`. Then a
cochain of degree `n` vanishes on the words with more than `n` letters. -/
theorem apply_eq_zero_of_mem_ar (hA : 𝓐.IsNonneg) (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥)
    (hφ : φ ∈ cochains 𝓦 n) {r : ℕ} (hr : n < r) {c : GSym 𝓦.gr} (hc : c ∈ ar 𝓦.gr r) :
    φ c = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker φ)).2 ?_ hc
  rintro c ⟨l, hl, hl'⟩
  rw [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at hl'
  change φ c = 0
  rcases eq_zero_or_sum_le_of_word neg hl with rfl | h
  · exact map_zero φ
  · have h' := hφ.1 _ _ (hl.mem_wt fun i ↦ i)
    rwa [List.map_id', hA _ (by lia), Submodule.mem_bot] at h'

/-- If `𝓐` has no elements of negative degree and `𝓦` is zero in all degrees `i ≥ 0`, then the
cochains of negative degree are zero. -/
theorem eq_zero_of_mem_cochains_of_neg (hA : 𝓐.IsNonneg) (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥)
    (hφ : φ ∈ cochains 𝓦 n) (hn : n < 0) : φ = 0 :=
  hom_ext_ar fun _ _ hc ↦ apply_eq_zero_of_mem_ar hA neg hφ (by lia) hc

/-- The part of a cochain on the words with `r` letters. -/
noncomputable def arityPart (φ : GSym 𝓦.gr →ₗ[k] A) (r : ℕ) : GSym 𝓦.gr →ₗ[k] A :=
  glue fun s ↦ if s = r then φ else 0

theorem arityPart_apply (φ : GSym 𝓦.gr →ₗ[k] A) (r : ℕ) {s : ℕ} {c : GSym 𝓦.gr}
    (hc : c ∈ ar 𝓦.gr s) : arityPart φ r c = if s = r then φ c else 0 := by
  rw [arityPart, glue_apply _ hc]
  split_ifs <;> rfl

theorem arityPart_mem_cochains (hφ : φ ∈ cochains 𝓦 n) (r : ℕ) :
    arityPart φ r ∈ cochains 𝓦 n := by
  have h (s : ℕ) : (if s = r then φ else 0) ∈ cochains 𝓦 n := by
    split_ifs
    exacts [hφ, zero_mem _]
  exact ⟨isHomog_glue fun s ↦ (h s).1, .glue fun s ↦ (h s).2⟩

/-- Let `𝓐` have no elements of negative degree, and let `𝓦` be zero in all degrees `i ≥ 0`. Then a
cochain of degree `n` is the sum of its parts on the words with at most `n` letters. -/
theorem eq_sum_arityPart (hA : 𝓐.IsNonneg) (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥)
    (hφ : φ ∈ cochains 𝓦 n) : φ = ∑ r ∈ Finset.range (n.toNat + 1), arityPart φ r :=
  hom_ext_ar fun s c hc ↦ by
    rw [LinearMap.sum_apply, Finset.sum_congr rfl fun r _ ↦ arityPart_apply φ r hc,
      Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact apply_eq_zero_of_mem_ar hA neg hφ (by simp at h; lia) hc

end Arity

variable {k A M : Type*} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Module A M]

/-! ### Linear functionals and linear cochains -/

/-- The `A`-linear functionals of degree `n` on a graded module `𝓜` over a commutative algebra `A`
in degree zero: the `A`-linear maps `M → A` which vanish on all homogeneous parts of `𝓜` except the
part of degree `-n`. -/
def linearFunctionals (𝓜 : GrModule (Cdga.ofComm k A) M) (n : ℤ) : Submodule A (M →ₗ[A] A) where
  carrier := {ξ | ∀ i, i ≠ -n → ∀ x ∈ 𝓜.gr i, ξ x = 0}
  add_mem' h h' i hi x hx := by rw [LinearMap.add_apply, h i hi x hx, h' i hi x hx, add_zero]
  zero_mem' _ _ _ _ := rfl
  smul_mem' a ξ h i hi x hx := by rw [LinearMap.smul_apply, h i hi x hx, smul_zero]

variable {𝓜 : GrModule (Cdga.ofComm k A) M} {n m : ℤ}

theorem mem_linearFunctionals {ξ : M →ₗ[A] A} :
    ξ ∈ linearFunctionals 𝓜 n ↔ ∀ i, i ≠ -n → ∀ x ∈ 𝓜.gr i, ξ x = 0 := .rfl

/-- Two linear functionals of degree `n` are equal if they agree on the part of degree `-n`. -/
theorem linearFunctionals_ext {ξ η : linearFunctionals 𝓜 n}
    (h : ∀ x ∈ 𝓜.gr (-n), (ξ : M →ₗ[A] A) x = (η : M →ₗ[A] A) x) : ξ = η :=
  Subtype.ext <| LinearMap.ext fun x ↦ by
    induction x using Decomposition.inductionOn 𝓜.gr with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | @homogeneous i x =>
      obtain rfl | hi := eq_or_ne i (-n)
      · exact h x x.2
      · rw [ξ.2 i hi x x.2, η.2 i hi x x.2]

/-- Over a commutative algebra in degree zero the condition that a map is multilinear does not
depend on the degree of the map. -/
theorem IsLin.of_ofComm {X : Type*} [AddCommGroup X] [Module k X] [Module A X]
    {f : GSym 𝓜.gr →ₗ[k] X} (hf : IsLin 𝓜 n f) : IsLin 𝓜 m f := fun i a ha x c ↦ by
  rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
  · rw [hf ha, mul_zero, mul_zero]
  · rw [hf ha, zero_smul, smul_zero, smul_zero]

variable [IsScalarTower k A M]

theorem isHomog_of_mem_linearFunctionals {ξ : M →ₗ[A] A} (hξ : ξ ∈ linearFunctionals 𝓜 n) :
    IsHomog 𝓜.gr (Cdga.ofComm k A).gr n (ξ.restrictScalars k) := fun i x hx ↦
  Cdga.mem_ofComm_gr.2 <| or_iff_not_imp_left.2 fun h ↦ hξ i (by lia) x hx

variable (𝓜 n) in
/-- The cochain of degree `n` which is given by a linear functional `ξ` of degree `n`. Its value on
a single letter `x` is `ξ x`, and it vanishes on all words whose number of letters is not one. -/
noncomputable def linearCochain : linearFunctionals 𝓜 n →ₗ[k] cochains 𝓜 n where
  toFun ξ := ⟨(ξ : M →ₗ[A] A).restrictScalars k ∘ₗ letter 𝓜.gr, by
    have h := (isHomog_of_mem_linearFunctionals ξ.2).comp isHomog_letter
    rw [zero_add] at h
    exact ⟨h, (isLin_comp_letter _).of_ofComm⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem linearCochain_apply (ξ : linearFunctionals 𝓜 n) (c : GSym 𝓜.gr) :
    (linearCochain 𝓜 n ξ : GSym 𝓜.gr →ₗ[k] A) c = (ξ : M →ₗ[A] A) (letter 𝓜.gr c) := rfl

/-- The cochain which is given by `a • ξ` for `a : A`. -/
theorem linearCochain_smul (a : A) (ξ : linearFunctionals 𝓜 n) :
    (linearCochain 𝓜 n (a • ξ) : GSym 𝓜.gr →ₗ[k] A) =
      a • (linearCochain 𝓜 n ξ : GSym 𝓜.gr →ₗ[k] A) := rfl

/-! ### Linear functionals on projective modules -/

omit [IsScalarTower k A M] in
/-- The homogeneous linear functionals separate the points of a graded projective module. -/
theorem eq_of_linearFunctionals_eq [Module.Projective A M] {x y : M}
    (h : ∀ n, ∀ ξ ∈ linearFunctionals 𝓜 n, ξ x = ξ y) : x = y := by
  obtain ⟨σ, hσ, hσe⟩ := exists_homogeneous_coord 𝓜.baseGr (projective_gr_of_projective 𝓜.baseGr)
  rw [← hσe x, ← hσe y]
  exact congrArg _ <| Finsupp.ext fun i ↦
    h (-i.1) (FunLike.evalLinearMap A ((Σ j, 𝓜.baseGr j) →₀ A) i ∘ₗ σ) fun j hj z hz ↦
      hσ j z hz i fun hi ↦ hj (by rw [neg_neg, hi])

omit [IsScalarTower k A M] in
/-- **Finite frames.** If the homogeneous part of degree `i` of a graded projective module is
finitely generated, then it has a finite dual basis: there are finitely many elements `e j` of
degree `i` and linear functionals `ε j` of degree `-i` with `x = ∑ j, ε j x • e j` for all `x` of
degree `i`. -/
theorem exists_finite_frame [Module.Projective A M] {i : ℤ} (hi : (𝓜.baseGr i).FG) :
    ∃ (r : ℕ) (e : Fin r → M) (ε : Fin r → linearFunctionals 𝓜 (-i)),
      (∀ j, e j ∈ 𝓜.gr i) ∧ ∀ x ∈ 𝓜.gr i, ∑ j, (ε j : M →ₗ[A] A) x • e j = x := by
  have := projective_gr_of_projective 𝓜.baseGr i
  have := Module.Finite.iff_fg.2 hi
  obtain ⟨r, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective A (𝓜.baseGr i)
  let p : M →ₗ[A] 𝓜.baseGr i :=
    DirectSum.component A ℤ (fun i ↦ 𝓜.baseGr i) i ∘ₗ (decomposeLinearEquiv 𝓜.baseGr).toLinearMap
  have hp {j : ℤ} {x : M} (hx : x ∈ 𝓜.gr j) : (p x : M) = if j = i then x else 0 := by
    change (decompose 𝓜.baseGr x i : M) = _
    split_ifs with h
    · subst h
      exact decompose_of_mem_same 𝓜.baseGr hx
    · exact decompose_of_mem_ne 𝓜.baseGr hx h
  refine ⟨r, fun j ↦ f fun l ↦ if j = l then 1 else 0,
    fun j ↦ ⟨LinearMap.proj j ∘ₗ g ∘ₗ p, fun l hl x hx ↦ ?_⟩, fun j ↦ (f _).2, fun x hx ↦ ?_⟩
  · have h : p x = 0 := Subtype.ext ((hp hx).trans (ite_eq_right fun h ↦ hl (by rw [neg_neg, h])))
    change g (p x) j = 0
    rw [h, map_zero, Pi.zero_apply]
  · have h : p x = ⟨x, hx⟩ := Subtype.ext ((hp hx).trans (ite_eq_left rfl))
    have h' := congrArg (𝓜.baseGr i).subtype (LinearMap.congr_fun hfg ⟨x, hx⟩)
    rw [LinearMap.comp_apply, f.pi_apply_eq_sum_univ, map_sum] at h'
    simp only [map_smul] at h'
    refine .trans (Finset.sum_congr rfl fun j _ ↦ ?_) h'
    change g (p x) j • _ = _
    rw [h]
    rfl

omit [IsScalarTower k A M] in
/-- A linear functional of degree `-i` in terms of a finite frame of the part of degree `i`. -/
theorem linearFunctionals_eq_sum {i : ℤ} {r : ℕ} {e : Fin r → M}
    {ε : Fin r → linearFunctionals 𝓜 (-i)}
    (hε : ∀ x ∈ 𝓜.gr i, ∑ j, (ε j : M →ₗ[A] A) x • e j = x) (ξ : linearFunctionals 𝓜 (-i)) :
    ξ = ∑ j, (ξ : M →ₗ[A] A) (e j) • ε j := linearFunctionals_ext fun x hx ↦ by
  rw [neg_neg] at hx
  conv_lhs => rw [← hε x hx]
  rw [map_sum, Submodule.coe_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-! ### Euler's formula -/

section Euler

variable {φ : GSym 𝓜.gr →ₗ[k] A}

/-- The product with a linear cochain as a sum over the terms of the coproduct. -/
theorem cup_linearCochain (m : ℤ) (ξ : linearFunctionals 𝓜 n) (ψ : GSym 𝓜.gr →ₗ[k] A)
    (c : GSym 𝓜.gr) : cup m (linearCochain 𝓜 n ξ : GSym 𝓜.gr →ₗ[k] A) ψ c =
      (m * n).negOnePow • TensorProduct.lift
        ((linearCochain 𝓜 n ξ : GSym 𝓜.gr →ₗ[k] A).smulRight ψ) (comul c) := by
  set α : GSym 𝓜.gr →ₗ[k] A := (linearCochain 𝓜 n ξ : GSym 𝓜.gr →ₗ[k] A)
  have h : LinearMap.mul' k A ∘ₗ TensorProduct.map (α ∘ₗ sg (GSym.gr 𝓜.gr) m) ψ =
      (m * n).negOnePow • TensorProduct.lift (α.smulRight ψ) := TensorProduct.ext' fun y z ↦ by
    have h' : _ = (m * n).negOnePow • α (sg (GSym.gr 𝓜.gr) m y) :=
      (linearCochain 𝓜 n ξ).2.1.sg_apply m y
    rw [Cdga.sg_of_mem_zero _ _ (Cdga.mem_ofComm_gr_zero _)] at h'
    change α (sg (GSym.gr 𝓜.gr) m y) * ψ z = (m * n).negOnePow • (α y * ψ z)
    rw [← smul_mul_assoc]
    refine congrArg (· * ψ z) ?_
    rw [h', smul_smul, Int.units_mul_self, one_smul]
  exact LinearMap.congr_fun h (comul c)

omit [IsScalarTower k A M] in
/-- The contraction of a cochain with a letter `x` is `A`-linear in `x`. -/
theorem curry_smul_of_mem_cochains (hφ : φ ∈ cochains 𝓜 n) (a : A) (x : M) :
    curry φ (a • x) = a • curry φ x := LinearMap.ext fun c ↦ by
  have h := hφ.2 (Cdga.mem_ofComm_gr_zero a) x c
  rwa [mul_zero, Int.negOnePow_zero, one_smul] at h

omit [IsScalarTower k A M] in
/-- Let `𝓜` be zero in all degrees `i ≥ 0`. This is the contraction of a cochain `φ` of degree `n`
with a letter `x` in terms of frames of the parts of `𝓜`. The parts of degree `i < -n` do not
contribute, because the contraction of `φ` with a letter of degree `i` has the negative degree
`n + i`, and all cochains of negative degree are zero. -/
theorem curry_eq_sum (neg : ∀ i, 0 ≤ i → 𝓜.gr i = ⊥) (hφ : φ ∈ cochains 𝓜 n) {r : ℤ → ℕ}
    {e : ∀ i, Fin (r i) → M} {ε : ∀ i, Fin (r i) → linearFunctionals 𝓜 (-i)}
    (hε : ∀ i, ∀ x ∈ 𝓜.gr i, ∑ j, (ε i j : M →ₗ[A] A) x • e i j = x) (x : M) :
    curry φ x = ∑ i ∈ Finset.Icc (-n) (-1), ∑ j, (ε i j : M →ₗ[A] A) x • curry φ (e i j) := by
  induction x using Decomposition.inductionOn 𝓜.gr with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_smul, Finset.sum_add_distrib, hx, hy]
  | @homogeneous m x =>
    have h₀ (i : ℤ) (hi : i ≠ m) :
        ∑ j, (ε i j : M →ₗ[A] A) x • curry φ (e i j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [(ε i j).2 m (by rw [neg_neg]; exact hi.symm) x x.2, zero_smul]
    by_cases hm : m ∈ Finset.Icc (-n) (-1)
    · rw [Finset.sum_eq_single m (fun i _ hi ↦ h₀ i hi) fun h ↦ absurd hm h]
      conv_lhs => rw [← hε m x x.2]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ curry_smul_of_mem_cochains hφ _ _
    · rw [Finset.sum_eq_zero fun i hi ↦ h₀ i fun h ↦ hm (h ▸ hi)]
      rcases le_or_gt 0 m with h | h
      · have hx : (x : M) = 0 := (Submodule.mem_bot k).1 (neg m h ▸ x.2)
        rw [hx, map_zero]
      · exact eq_zero_of_mem_cochains_of_neg (Cdga.isFormAlgebra_ofComm k A).isNonneg neg
          ⟨isHomog_curry hφ.1 x.2, hφ.2.curry x.2⟩ (by rw [Finset.mem_Icc] at hm; lia)

/-- **Euler's formula.** Let `𝓜` be zero in all degrees `i ≥ 0`, and let `φ` be a cochain of degree
`n` which vanishes on all words whose number of letters is not `ℓ`. Then `ℓ • φ` is a sum of
products of linear cochains and of contractions of `φ` with the elements of frames of the parts of
degree `-n, …, -1`. -/
theorem smul_eq_sum_cup (neg : ∀ i, 0 ≤ i → 𝓜.gr i = ⊥) (hφ : φ ∈ cochains 𝓜 n) {ℓ : ℕ}
    (hℓ : ∀ s, s ≠ ℓ → ∀ c ∈ ar 𝓜.gr s, φ c = 0) {r : ℤ → ℕ}
    {e : ∀ i, Fin (r i) → M} {ε : ∀ i, Fin (r i) → linearFunctionals 𝓜 (-i)}
    (hε : ∀ i, ∀ x ∈ 𝓜.gr i, ∑ j, (ε i j : M →ₗ[A] A) x • e i j = x) :
    ℓ • φ = ∑ i ∈ Finset.Icc (-n) (-1), ∑ j, ((n + i) * -i).negOnePow •
      cup (n + i) (linearCochain 𝓜 (-i) (ε i j) : GSym 𝓜.gr →ₗ[k] A) (curry φ (e i j)) := by
  refine hom_ext_ar fun s c hc ↦ ?_
  have h₁ : (ℓ • φ) c = symm (curry φ) c := by
    rw [symm_curry φ hc, LinearMap.smul_apply]
    by_cases h : s = ℓ
    · rw [h]
    · rw [hℓ s h c hc, smul_zero, smul_zero]
  let Λ : (GSym 𝓜.gr →ₗ[k] GSym 𝓜.gr →ₗ[k] A) →ₗ[k] A :=
    LinearMap.applyₗ (comul c) ∘ₗ TensorProduct.uncurry (.id k) _ _ _
  have h₂ : curry φ ∘ₗ letter 𝓜.gr = ∑ i ∈ Finset.Icc (-n) (-1), ∑ j,
      (linearCochain 𝓜 (-i) (ε i j) : GSym 𝓜.gr →ₗ[k] A).smulRight (curry φ (e i j)) :=
    LinearMap.ext fun y ↦ by
      rw [LinearMap.comp_apply, curry_eq_sum neg hφ hε]
      simp only [LinearMap.sum_apply]
      rfl
  rw [h₁, symm_eq_lift_comul]
  change Λ _ = _
  rw [h₂]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.smul_apply, cup_linearCochain, smul_smul, Int.units_mul_self, one_smul]
  rfl

end Euler

/-! ### Generators of the Chevalley–Eilenberg algebra -/

section Generators

open CEAlg

variable [Algebra ℚ k] [Module.Projective A M] (neg : ∀ i, 0 ≤ i → 𝓜.gr i = ⊥)
  (fin : ∀ i, (𝓜.baseGr i).FG)

include neg fin

/-- The cochains which are supported on words with exactly `ℓ` letters belong to each subalgebra
which contains the functions and the linear cochains. The proof is by induction on `ℓ` with Euler's
formula. -/
private theorem ofCochain_mem_of_arity {S : Subalgebra k (CEAlg 𝓜)}
    (h₀ : ∀ a : A, ofCochain 0 ⟨constCochain 𝓜.gr a,
      constCochain_mem_cochains (Cdga.mem_ofComm_gr_zero a)⟩ ∈ S)
    (h₁ : ∀ n ξ, ofCochain n (linearCochain 𝓜 n ξ) ∈ S) (ℓ : ℕ) (n : ℤ) (φ : cochains 𝓜 n)
    (hφ : ∀ s, s ≠ ℓ → ∀ c ∈ ar 𝓜.gr s, (φ : GSym 𝓜.gr →ₗ[k] A) c = 0) : ofCochain n φ ∈ S := by
  induction ℓ generalizing n with
  | zero =>
    by_cases hn : n = 0
    · subst hn
      have h : φ = ⟨constCochain 𝓜.gr ((φ : GSym 𝓜.gr →ₗ[k] A) 1),
          constCochain_mem_cochains (Cdga.mem_ofComm_gr_zero _)⟩ := Subtype.ext <|
        eq_constCochain_of_nonpos (Cdga.isFormAlgebra_ofComm k A).isNonneg neg le_rfl φ.2
      rw [h]
      exact h₀ _
    · have h : φ = 0 := Subtype.ext <| hom_ext_ar fun s c hc ↦ by
        by_cases hs : s = 0
        · subst hs
          have h' := φ.2.1 0 1 SetLike.GradedOne.one_mem
          rcases Cdga.mem_ofComm_gr.1 h' with h' | h'
          · exact absurd (by lia) hn
          · rw [eq_counit_smul_one hc, map_smul, h', smul_zero, map_smul]
            exact (smul_zero _).symm
        · exact hφ s hs c hc
      rw [h, map_zero]
      exact zero_mem S
  | succ ℓ ih =>
    choose r e ε he hε using fun i ↦ exists_finite_frame (fin i)
    have mem (i : ℤ) (j : Fin (r i)) : curry (φ : GSym 𝓜.gr →ₗ[k] A) (e i j) ∈
        cochains 𝓜 (n + i) := ⟨isHomog_curry φ.2.1 (he i j), φ.2.2.curry (he i j)⟩
    have mem' (i : ℤ) (j : Fin (r i)) : cup (n + i) (linearCochain 𝓜 (-i) (ε i j) :
        GSym 𝓜.gr →ₗ[k] A) (curry (φ : GSym 𝓜.gr →ₗ[k] A) (e i j)) ∈ cochains 𝓜 n := by
      have h := cup_mem_cochains (linearCochain 𝓜 (-i) (ε i j)).2 (mem i j)
      rwa [show -i + (n + i) = n by ring] at h
    have h : (ℓ + 1) • φ = ∑ i ∈ Finset.Icc (-n) (-1), ∑ j, ((n + i) * -i).negOnePow •
        (⟨_, mem' i j⟩ : cochains 𝓜 n) := Subtype.ext <| by
      refine (smul_eq_sum_cup neg φ.2 hφ hε).trans ?_
      simp only [Submodule.coe_sum, coe_units_smul_cochains]
    have h' : (ℓ + 1) • ofCochain n φ ∈ S := by
      rw [← map_nsmul, h]
      simp only [map_sum, ofCochain_units_smul]
      refine sum_mem fun i _ ↦ sum_mem fun j _ ↦
        units_smul_mem (Subalgebra.toSubmodule S) _ ?_
      have h' := S.mul_mem (h₁ (-i) (ε i j)) (ih (n + i) ⟨_, mem i j⟩ fun s hs c hc ↦
        hφ (s + 1) (by lia) _ (ι_mul_mem_ar (he i j) hc))
      rw [ofCochain_mul_ofCochain] at h'
      rwa [Subalgebra.mem_toSubmodule,
        ofCochain_congr (show n = -i + (n + i) by ring) (ψ := ⟨_, _⟩) rfl]
    have hr : algebraMap ℚ k ((ℓ + 1 : ℚ)⁻¹) • ((ℓ + 1) • ofCochain n φ) = ofCochain n φ := by
      rw [← Nat.cast_smul_eq_nsmul k, smul_smul, ← map_natCast (algebraMap ℚ k), ← map_mul,
        Nat.cast_add, Nat.cast_one, inv_mul_cancel₀ ℓ.cast_add_one_ne_zero, map_one, one_smul]
    rw [← hr]
    exact S.smul_mem h' _

/-- **Functions and linear functionals generate the Chevalley–Eilenberg algebra.** Let the base ring
`k` contain the rational numbers. Let `𝓜` be a graded projective module over a commutative algebra
`A` in degree zero which is zero in all degrees `i ≥ 0` and whose homogeneous parts are finitely
generated. Then a subalgebra of the Chevalley–Eilenberg algebra which contains the functions and the
linear functionals of all degrees contains everything.

The hypothesis on `k` is necessary. For example, let `A = k` be a field in which `2 = 0`, and let
`𝓜` be free with one generator `x` of degree `-2` and the dual functional `ξ`. Then the square of
`ξ` is zero, but there is a cochain with the value `1` on `x * x`. -/
theorem CEAlg.subalgebra_eq_top {S : Subalgebra k (CEAlg 𝓜)}
    (h₀ : ∀ a : A, ofCochain 0 ⟨constCochain 𝓜.gr a,
      constCochain_mem_cochains (Cdga.mem_ofComm_gr_zero a)⟩ ∈ S)
    (h₁ : ∀ n ξ, ofCochain n (linearCochain 𝓜 n ξ) ∈ S) : S = ⊤ :=
  eq_top_iff.2 fun x _ ↦ mem_of_component_mem (S := Subalgebra.toSubmodule S) fun n ↦ by
    have h := eq_sum_arityPart (Cdga.isFormAlgebra_ofComm k A).isNonneg neg (component n x).2
    have h' : component n x = ∑ r ∈ Finset.range (n.toNat + 1),
        ⟨_, arityPart_mem_cochains (component n x).2 r⟩ := Subtype.ext <| by
      rw [Submodule.coe_sum]
      exact h
    rw [h', map_sum]
    exact sum_mem fun r _ ↦ ofCochain_mem_of_arity neg fin h₀ h₁ r n _ fun s hs c hc ↦
      (arityPart_apply _ r hc).trans (ite_eq_right hs)

/-- Two homomorphisms from the Chevalley–Eilenberg algebra to an algebra `C` are equal if they agree
on functions and on linear functionals. The hypotheses on `k` and `𝓜` are those of
`CEAlg.subalgebra_eq_top`. -/
theorem CEAlg.algHom_ext {C : Type*} [Semiring C] [Algebra k C] {f g : CEAlg 𝓜 →ₐ[k] C}
    (h₀ : ∀ a : A,
      f (ofCochain 0 ⟨constCochain 𝓜.gr a, constCochain_mem_cochains (Cdga.mem_ofComm_gr_zero a)⟩) =
        g (ofCochain 0 ⟨constCochain 𝓜.gr a,
          constCochain_mem_cochains (Cdga.mem_ofComm_gr_zero a)⟩))
    (h₁ : ∀ n ξ, f (ofCochain n (linearCochain 𝓜 n ξ)) = g (ofCochain n (linearCochain 𝓜 n ξ))) :
    f = g := by
  have h := CEAlg.subalgebra_eq_top neg fin (S := AlgHom.equalizer f g) h₀ h₁
  exact AlgHom.ext fun x ↦ (h ▸ Algebra.mem_top : x ∈ AlgHom.equalizer f g)

/-- Two homomorphisms of dg algebras from the Chevalley–Eilenberg algebra of an `L∞`-algebroid to a
commutative dg algebra `𝓒` are equal if they agree on functions and on linear functionals. The
hypotheses on `k` and `𝓜` are those of `CEAlg.subalgebra_eq_top`. -/
theorem ceCdga_hom_ext_of_linearCochain {t : LInfAlgebroid 𝓜} {C : Type*} [Ring C] [Algebra k C]
    {𝓒 : Cdga k C} {f g : CdgaHom (ceCdga t) 𝓒}
    (h₀ : ∀ a, f.toAlgHom ((ceFunctions t).toAlgHom a) = g.toAlgHom ((ceFunctions t).toAlgHom a))
    (h₁ : ∀ n ξ, f.toAlgHom (ofCochain n (linearCochain 𝓜 n ξ)) =
      g.toAlgHom (ofCochain n (linearCochain 𝓜 n ξ))) : f = g :=
  CdgaHom.ext <| DFunLike.congr_fun <| CEAlg.algHom_ext neg fin (f := f.toAlgHom)
    (g := g.toAlgHom) h₀ h₁

end Generators

end HolFol
