module

public import Resolution.Higher.Weights
public import HolFol.Algebroid

/-!
# The projections of an operation to its weights

Let a graded module have a second grading by integers, its weights, and let `N` be a module that is
graded by weights. Every linear map `f` from the words in the letters of the module to `N` has a
component `weightProj h 𝒩 v f` of weight `v`, for every integer `v`. On words of total weight `D`
it is the component of weight `D + v` of the values of `f`. For a multilinear map of finite free
modules with polynomial coefficients this is the projection `π_v` that replaces each coefficient by
one of its homogeneous components.

The projections are special cases of the following construction. Let `T D` be linear maps, one for
each integer `D`. Then `byWeight h T f` is the composition of `f` with `T D` on the words of total
weight `D`.

The projections are idempotent and orthogonal to each other, and a map has the weight `v` if and
only if it is fixed by the projection to the weight `v`. They commute with the composition with maps
that preserve the weights, in particular with the differential `f ↦ δ ∘ f - (-1) ^ m f ∘ δ` on the
maps of degree `m` (`weightProj_differential`). On every word a linear map is the finite sum of its
components (`finsum_weightProj_apply`).
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym TensorProduct

namespace Resolution

variable {k : Type*} [CommRing k] {W : Type*} [AddCommGroup W] [Module k W]
  {𝒲 𝒰 : ℤ → Submodule k W} [Decomposition 𝒲] [Decomposition 𝒰]
  {N : Type*} [AddCommGroup N] [Module k N] {𝒩 : ℤ → Submodule k N} [Decomposition 𝒩]
  {N' : Type*} [AddCommGroup N'] [Module k N'] {𝒩' : ℤ → Submodule k N'} [Decomposition 𝒩']

/-! ### Maps that are given on the words of each weight -/

section WordWeight

private theorem byWeight_aux (h : Compatible 𝒲 𝒰) (T : ℤ → N →ₗ[k] N') (f : GSym 𝒲 →ₗ[k] N) {D : ℤ}
    {c : GSym 𝒲} (hc : c ∈ wordWeight 𝒲 𝒰 D) :
    letI := wordDecomposition h
    (DirectSum.toModule k ℤ N' (fun D ↦ T D ∘ₗ f ∘ₗ (wordWeight 𝒲 𝒰 D).subtype) ∘ₗ
        (decomposeLinearEquiv (wordWeight 𝒲 𝒰)).toLinearMap) c = T D (f c) := by
  let := wordDecomposition h
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply,
    decompose_of_mem _ hc, ← lof_eq_of k, toModule_lof]
  rfl

/-- Let `T` be a family of linear maps that is indexed by the integers. The map `byWeight h T f` is
the composition of `f` with `T D` on the words of total weight `D`. -/
def byWeight (h : Compatible 𝒲 𝒰) (T : ℤ → N →ₗ[k] N') :
    (GSym 𝒲 →ₗ[k] N) →ₗ[k] GSym 𝒲 →ₗ[k] N' where
  toFun f :=
    letI := wordDecomposition h
    DirectSum.toModule k ℤ N' (fun D ↦ T D ∘ₗ f ∘ₗ (wordWeight 𝒲 𝒰 D).subtype) ∘ₗ
      (decomposeLinearEquiv (wordWeight 𝒲 𝒰)).toLinearMap
  map_add' f g := hom_ext_wordWeight h fun D c hc ↦ by
    rw [LinearMap.add_apply]
    refine (byWeight_aux h T (f + g) hc).trans (Eq.trans ?_
      (congrArg₂ (· + ·) (byWeight_aux h T f hc) (byWeight_aux h T g hc)).symm)
    rw [LinearMap.add_apply, map_add]
  map_smul' r f := hom_ext_wordWeight h fun D c hc ↦ by
    rw [LinearMap.smul_apply, RingHom.id_apply]
    refine (byWeight_aux h T (r • f) hc).trans (Eq.trans ?_
      (congrArg (r • ·) (byWeight_aux h T f hc)).symm)
    rw [LinearMap.smul_apply, map_smul]

theorem byWeight_apply (h : Compatible 𝒲 𝒰) (T : ℤ → N →ₗ[k] N') (f : GSym 𝒲 →ₗ[k] N) {D : ℤ}
    {c : GSym 𝒲} (hc : c ∈ wordWeight 𝒲 𝒰 D) : byWeight h T f c = T D (f c) :=
  byWeight_aux h T f hc

/-- If `f` maps the part `wt 𝒲 w γ` of the words, for example the words of given degree, to `S`, and
if all maps `T D` map `S` to `S'`, then `byWeight h T f` maps this part to `S'`. -/
theorem byWeight_mem (h : Compatible 𝒲 𝒰) {T : ℤ → N →ₗ[k] N'} {f : GSym 𝒲 →ₗ[k] N} {Γ : Type*}
    [AddCommMonoid Γ] (w : ℤ → Γ) {γ : Γ} {S : Submodule k N} {S' : Submodule k N'}
    (hf : ∀ c ∈ wt 𝒲 w γ, f c ∈ S) (hS : ∀ D, ∀ x ∈ S, T D x ∈ S') {c : GSym 𝒲}
    (hc : c ∈ wt 𝒲 w γ) : byWeight h T f c ∈ S' := by
  have key : (⨆ D, wordWeight 𝒲 𝒰 D ⊓ wt 𝒲 w γ) ≤ S'.comap (byWeight h T f) :=
    iSup_le fun D b hb ↦ by
      rw [Submodule.mem_comap, byWeight_apply h T f hb.1]
      exact hS D _ (hf b hb.2)
  exact key (mem_iSup_wordWeight h w hc)

/-- Let the scalars have weights that add up with the weights of the letters, and let the maps `T`
be linear in the sense that `T (d + e)` sends the product with a scalar of weight `d` to the product
with the value of `T e`. Then `byWeight h T f` is multilinear. -/
theorem isLin_byWeight {A : Type*} [Ring A] [Algebra k A] {𝓐 : Cdga k A} [Module A W] [Module A N']
    {𝓦 : GrModule 𝓐 W} {𝒜 : ℤ → Submodule k A} (h : Compatible 𝓦.gr 𝒰)
    (span : ∀ i, 𝓐.gr i ≤ ⨆ d, 𝓐.gr i ⊓ 𝒜 d)
    (smul_mem : ∀ {d e a x}, a ∈ 𝒜 d → x ∈ 𝒰 e → a • x ∈ 𝒰 (d + e)) {m : ℤ} {T : ℤ → N →ₗ[k] N'}
    {f : GSym 𝓦.gr →ₗ[k] N}
    (hT : ∀ {i d a}, a ∈ 𝓐.gr i → a ∈ 𝒜 d → ∀ e x c, T (d + e) (f (ι 𝓦.gr (a • x) * c)) =
      (m * i).negOnePow • a • T e (f (ι 𝓦.gr x * c))) : IsLin 𝓦 m (byWeight h T f) := by
  intro i a ha x c
  refine Submodule.iSup_induction (fun d ↦ 𝓐.gr i ⊓ 𝒜 d)
    (motive := fun a ↦ byWeight h T f (ι 𝓦.gr (a • x) * c) =
      (m * i).negOnePow • a • byWeight h T f (ι 𝓦.gr x * c)) (span i ha) ?_ (by simp)
    fun a b ha hb ↦ by simp only [add_smul, map_add, add_mul, smul_add, ha, hb]
  intro d a ⟨ha, had⟩
  induction x using Decomposition.inductionOn 𝒰 with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, add_mul, hx, hy]
  | @homogeneous e x =>
    let _ := wordDecomposition h
    induction c using Decomposition.inductionOn (wordWeight 𝓦.gr 𝒰) with
    | zero => simp
    | add c c' hc hc' => simp only [mul_add, map_add, smul_add, hc, hc']
    | @homogeneous D c =>
      rw [byWeight_apply h T f (ι_mul_mem_wordWeight h (smul_mem had x.2) c.2),
        byWeight_apply h T f (ι_mul_mem_wordWeight h x.2 c.2), add_assoc, hT ha had]

end WordWeight

/-! ### The projections -/

/-- The projection `π_v` to the weight `v` of the linear maps on words: on words of total weight `D`
the map `weightProj h 𝒩 v f` is the component of weight `D + v` of `f`. -/
def weightProj (h : Compatible 𝒲 𝒰) (𝒩 : ℤ → Submodule k N) [Decomposition 𝒩] (v : ℤ) :
    (GSym 𝒲 →ₗ[k] N) →ₗ[k] GSym 𝒲 →ₗ[k] N :=
  byWeight h fun D ↦ degCut 𝒩 (· = D + v)

section Projections

variable (h : Compatible 𝒲 𝒰) {v w : ℤ} {f : GSym 𝒲 →ₗ[k] N}

theorem weightProj_apply {D : ℤ} {c : GSym 𝒲} (hc : c ∈ wordWeight 𝒲 𝒰 D) :
    weightProj h 𝒩 v f c = decompose 𝒩 (f c) (D + v) :=
  (byWeight_apply h _ f hc).trans (degCut_eq _ _)

theorem hasWeight_weightProj (v : ℤ) (f : GSym 𝒲 →ₗ[k] N) :
    HasWeight 𝒲 𝒰 𝒩 v (weightProj h 𝒩 v f) := fun D c hc ↦ by
  rw [weightProj_apply h hc]
  exact (decompose 𝒩 (f c) (D + v)).2

theorem weightProj_eq_self (hf : HasWeight 𝒲 𝒰 𝒩 v f) : weightProj h 𝒩 v f = f :=
  hom_ext_wordWeight h fun D c hc ↦ by
    rw [weightProj_apply h hc]
    exact decompose_of_mem_same _ (hf D c hc)

theorem weightProj_eq_zero (hf : HasWeight 𝒲 𝒰 𝒩 w f) (hv : v ≠ w) : weightProj h 𝒩 v f = 0 :=
  hom_ext_wordWeight h fun D c hc ↦ by
    rw [weightProj_apply h hc, LinearMap.zero_apply]
    exact decompose_of_mem_ne _ (hf D c hc) (by omega)

/-- A linear map has the weight `v` if and only if the projection to the weight `v` fixes it. -/
theorem hasWeight_iff_weightProj_eq : HasWeight 𝒲 𝒰 𝒩 v f ↔ weightProj h 𝒩 v f = f :=
  ⟨weightProj_eq_self h, fun e ↦ e ▸ hasWeight_weightProj h v f⟩

/-- The projections to the weights are idempotent. -/
theorem weightProj_weightProj_self (v : ℤ) (f : GSym 𝒲 →ₗ[k] N) :
    weightProj h 𝒩 v (weightProj h 𝒩 v f) = weightProj h 𝒩 v f :=
  weightProj_eq_self h (hasWeight_weightProj h v f)

/-- The projections to different weights are orthogonal. -/
theorem weightProj_weightProj_of_ne (hv : v ≠ w) (f : GSym 𝒲 →ₗ[k] N) :
    weightProj h 𝒩 v (weightProj h 𝒩 w f) = 0 :=
  weightProj_eq_zero h (hasWeight_weightProj h w f) hv

/-- If `f` maps the part `wt 𝒲 w γ` of the words, for example the words of given degree or the words
with a given number of letters, to a submodule that contains the components of its elements, then so
does every projection of `f`. -/
theorem weightProj_mem {Γ : Type*} [AddCommMonoid Γ] (w : ℤ → Γ) {γ : Γ} {S : Submodule k N}
    (hf : ∀ c ∈ wt 𝒲 w γ, f c ∈ S) (hS : ∀ x ∈ S, ∀ d, (decompose 𝒩 x d : N) ∈ S) {c : GSym 𝒲}
    (hc : c ∈ wt 𝒲 w γ) : weightProj h 𝒩 v f c ∈ S :=
  byWeight_mem h w hf (fun _ x hx ↦ by rw [degCut_eq]; exact hS x hx _) hc

/-- The projections to the weights preserve the degree of a map. -/
theorem isHomog_weightProj {ℳ : ℤ → Submodule k N} (h' : Compatible ℳ 𝒩) {m : ℤ}
    (hf : IsHomog (gr 𝒲) ℳ m f) : IsHomog (gr 𝒲) ℳ m (weightProj h 𝒩 v f) := fun i _ hc ↦
  weightProj_mem h _ (hf i) (h' (i + m)) hc

/-- If `f` vanishes on the words with `n` letters, then so do its projections. -/
theorem weightProj_eq_zero_of_mem_ar {n : ℕ} (hf : ∀ c ∈ ar 𝒲 n, f c = 0) {c : GSym 𝒲}
    (hc : c ∈ ar 𝒲 n) : weightProj h 𝒩 v f c = 0 :=
  (Submodule.mem_bot k).mp <| weightProj_mem h _ (S := ⊥)
    (fun c hc ↦ (Submodule.mem_bot k).mpr (hf c hc))
    (fun x hx D ↦ by rw [(Submodule.mem_bot k).mp hx]; simp) hc

theorem vanishLE_weightProj {n : ℕ} (hf : VanishLE n f) : VanishLE n (weightProj h 𝒩 v f) :=
  fun s hs _ hc ↦ weightProj_eq_zero_of_mem_ar h (hf s hs) hc

/-- The component of weight zero of an operation is its projection to the weight zero. -/
theorem weightProj_zero_eq_weightZero (f : GSym 𝒲 →ₗ[k] W) : weightProj h 𝒰 0 f = weightZero h f :=
  hom_ext_wordWeight h fun D c hc ↦ by
    rw [weightProj_apply h hc, weightZero_apply h hc, add_zero]

/-- The projections commute with the composition with a linear map that raises the weights of the
values by `e`. -/
theorem weightProj_comp_left {e : ℤ} {g : N →ₗ[k] N'} (hg : ∀ d, ∀ x ∈ 𝒩 d, g x ∈ 𝒩' (d + e))
    (v : ℤ) (f : GSym 𝒲 →ₗ[k] N) :
    weightProj h 𝒩' (v + e) (g ∘ₗ f) = g ∘ₗ weightProj h 𝒩 v f :=
  hom_ext_wordWeight h fun D c hc ↦ by
    rw [weightProj_apply h hc, LinearMap.comp_apply, LinearMap.comp_apply, weightProj_apply h hc,
      ← degCut_eq, ← degCut_eq, map_degCut_eq hg, add_assoc]

/-- The projections commute with the composition with a linear map that raises the weights of the
words by `e`. -/
theorem weightProj_comp_right {e : ℤ} {T : GSym 𝒲 →ₗ[k] GSym 𝒲}
    (hT : HasWeight 𝒲 𝒰 (wordWeight 𝒲 𝒰) e T) (v : ℤ) (f : GSym 𝒲 →ₗ[k] N) :
    weightProj h 𝒩 (v + e) (f ∘ₗ T) = weightProj h 𝒩 v f ∘ₗ T :=
  hom_ext_wordWeight h fun D c hc ↦ by
    rw [weightProj_apply h hc, LinearMap.comp_apply, LinearMap.comp_apply,
      weightProj_apply h (hT D c hc), show D + (v + e) = D + e + v by ring]

private theorem weightProj_finsum_aux (f : GSym 𝒲 →ₗ[k] N) (c : GSym 𝒲) :
    (Function.support fun v ↦ weightProj h 𝒩 v f c).Finite ∧
      ∑ᶠ v, weightProj h 𝒩 v f c = f c := by
  classical
  let _ := wordDecomposition h
  induction c using Decomposition.inductionOn (wordWeight 𝒲 𝒰) with
  | zero => simp
  | add c c' hc hc' =>
    simp only [map_add]
    exact ⟨(hc.1.union hc'.1).subset (Function.support_add _ _),
      by rw [finsum_add_distrib hc.1 hc'.1, hc.2, hc'.2]⟩
  | @homogeneous D c =>
    have e : (fun v ↦ weightProj h 𝒩 v f (c : GSym 𝒲)) =
        (fun d ↦ (decompose 𝒩 (f c) d : N)) ∘ Equiv.addLeft D :=
      funext fun v ↦ weightProj_apply h c.2
    have sub : (Function.support fun d ↦ (decompose 𝒩 (f c) d : N)) ⊆
        (decompose 𝒩 (f c)).support := fun d hd ↦ by
      simpa [DFinsupp.mem_support_iff] using hd
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [Function.support_comp_eq_preimage]
      exact ((decompose 𝒩 (f c)).support.finite_toSet.subset sub).preimage
        (Equiv.addLeft D).injective.injOn
    · rw [Function.comp_def,
        finsum_comp_equiv (Equiv.addLeft D) (f := fun d ↦ (decompose 𝒩 (f c) d : N)),
        finsum_eq_sum_of_support_subset _ sub]
      exact sum_support_decompose 𝒩 (f c)

/-- On every word only finitely many components of a linear map are nonzero. -/
theorem finite_support_weightProj_apply (f : GSym 𝒲 →ₗ[k] N) (c : GSym 𝒲) :
    (Function.support fun v ↦ weightProj h 𝒩 v f c).Finite := (weightProj_finsum_aux h f c).1

/-- On every word a linear map is the sum of its components. -/
theorem finsum_weightProj_apply (f : GSym 𝒲 →ₗ[k] N) (c : GSym 𝒲) :
    ∑ᶠ v, weightProj h 𝒩 v f c = f c := (weightProj_finsum_aux h f c).2

end Projections

/-! ### Multilinear maps -/

section Multilinear

variable {A : Type*} [Ring A] [Algebra k A] {𝓐 : Cdga k A} [Module A W] [Module A N]
  {𝓦 : GrModule 𝓐 W} {𝒜 : ℤ → Submodule k A}

omit [Algebra k A] in
/-- If the product with a scalar of weight `d` raises the weights by `d`, then the components of
the product are the products with the components. -/
theorem decompose_smul_of_mem {d : ℤ} {a : A} (ha : ∀ e, ∀ x ∈ 𝒩 e, a • x ∈ 𝒩 (d + e)) (x : N)
    (e : ℤ) : (decompose 𝒩 (a • x) (d + e) : N) = a • (decompose 𝒩 x e : N) := by
  induction x using Decomposition.inductionOn 𝒩 with
  | zero => simp
  | @homogeneous e' x =>
    have hx := ha e' x x.2
    by_cases h : e' = e
    · subst h
      rw [decompose_of_mem_same _ hx, decompose_of_mem_same _ x.2]
    · rw [decompose_of_mem_ne _ hx (by omega), decompose_of_mem_ne _ x.2 h, smul_zero]
  | add x y hx hy =>
    simp only [smul_add, decompose_add, DirectSum.add_apply, Submodule.coe_add, hx, hy]

/-- The components of a multilinear map are multilinear, if the scalars have weights that add up
with the weights of the module and of the values. -/
theorem isLin_weightProj (h : Compatible 𝓦.gr 𝒰) (span : ∀ i, 𝓐.gr i ≤ ⨆ d, 𝓐.gr i ⊓ 𝒜 d)
    (smul_mem : ∀ {d e a x}, a ∈ 𝒜 d → x ∈ 𝒰 e → a • x ∈ 𝒰 (d + e))
    (smul_mem' : ∀ {d e a x}, a ∈ 𝒜 d → x ∈ 𝒩 e → a • x ∈ 𝒩 (d + e)) {m : ℤ}
    {f : GSym 𝓦.gr →ₗ[k] N} (hf : IsLin 𝓦 m f) (v : ℤ) : IsLin 𝓦 m (weightProj h 𝒩 v f) :=
  isLin_byWeight h span smul_mem fun ha had e x c ↦ by
    rw [hf ha, map_units_smul, degCut_eq, degCut_eq, add_assoc,
      decompose_smul_of_mem fun e x hx ↦ smul_mem' had hx]

end Multilinear

/-! ### The differential -/

section Differential

variable {δ : W →ₗ[k] W}

/-- If an operator on the letters preserves the weights, then so does its extension to a derivation
of `GSym 𝒲`. -/
theorem der_mem_wordWeight (h : Compatible 𝒲 𝒰) {m : ℤ} (hδ : IsHomog 𝒲 𝒲 m δ)
    (hδ' : ∀ d, ∀ x ∈ 𝒰 d, δ x ∈ 𝒰 d) {D : ℤ} {c : GSym 𝒲} (hc : c ∈ wordWeight 𝒲 𝒰 D) :
    der δ c ∈ wordWeight 𝒲 𝒰 D := by
  have hf : HasWeight 𝒲 𝒰 𝒰 0 (δ ∘ₗ letter 𝒲) := fun D c hc ↦ by
    rw [add_zero]
    exact hδ' _ _ (letter_mem_of_mem_wordWeight hc)
  have key := hf.coder h (by simpa using hδ.comp isHomog_letter) D c hc
  rwa [add_zero] at key

/-- The differential `f ↦ δ ∘ f - (-1) ^ m f ∘ δ` on the operations of degree `m`, as the graded
commutator of the coderivation of `f` with the derivation of `GSym 𝒲` that extends `δ`. -/
theorem der_comp_coder_sub (hδ : IsHomog 𝒲 𝒲 1 δ) {m : ℤ} {f : GSym 𝒲 →ₗ[k] W}
    (hf : IsHomog (gr 𝒲) 𝒲 m f) :
    der δ ∘ₗ GSym.coder f - m.negOnePow • (GSym.coder f ∘ₗ der δ) =
      GSym.coder (δ ∘ₗ f - m.negOnePow • (f ∘ₗ der δ)) := by
  have key := coder_bracket (by simpa using hδ.comp isHomog_letter : IsHomog (gr 𝒲) 𝒲 1
    (δ ∘ₗ letter 𝒲)) hf
  rw [one_mul] at key
  refine key.trans (congrArg (fun g ↦ GSym.coder (g - m.negOnePow • (f ∘ₗ der δ))) ?_)
  exact LinearMap.ext fun c ↦ by simp

/-- **The projections commute with the differential.** Let `δ` be an operator of degree one on the
letters that preserves the weights. Then the projection `π_v` commutes with the differential
`f ↦ δ ∘ f - (-1) ^ m f ∘ δ` on the operations of degree `m`. -/
theorem weightProj_differential (h : Compatible 𝒲 𝒰) (hδ : IsHomog 𝒲 𝒲 1 δ)
    (hδ' : ∀ d, ∀ x ∈ 𝒰 d, δ x ∈ 𝒰 d) (m v : ℤ) (f : GSym 𝒲 →ₗ[k] W) :
    weightProj h 𝒰 v (δ ∘ₗ f - m.negOnePow • (f ∘ₗ der δ)) =
      δ ∘ₗ weightProj h 𝒰 v f - m.negOnePow • (weightProj h 𝒰 v f ∘ₗ der δ) := by
  have left := weightProj_comp_left h (𝒩 := 𝒰) (𝒩' := 𝒰) (e := 0) (g := δ)
    (fun d x hx ↦ by rw [add_zero]; exact hδ' d x hx) v f
  have right := weightProj_comp_right h (𝒩 := 𝒰) (e := 0) (T := der δ)
    (fun D c hc ↦ by rw [add_zero]; exact der_mem_wordWeight h hδ hδ' hc) v f
  rw [add_zero] at left right
  rw [map_sub, map_units_smul, left, right]

end Differential

end Resolution
