module

public import HolFol.LinearFunctionals
public import HolFol.PolynomialMappings

/-!
# `L∞`-morphisms and homomorphisms of Chevalley–Eilenberg algebras

Let `k` be a commutative ring which contains the rational numbers, let `A` be a commutative algebra
over `k`, and let `s` and `t` be `L∞`-algebroids on graded modules `𝓦` and `𝓜` over `A`. The
pull-back of cochains along an `L∞`-morphism `F` from `s` to `t` is a homomorphism `HolFol.cePull F`
of dg algebras from the Chevalley–Eilenberg algebra of `t` to the Chevalley–Eilenberg algebra of
`s`, and it is the identity on functions. Here we show that all such homomorphisms arise in this
way, each from exactly one `L∞`-morphism, if `𝓜` is projective, zero in all degrees `i ≥ 0`, and
finitely generated in each degree. There is no hypothesis on `𝓦`, and the degrees of `𝓜` can be
unbounded below. The cochains are all homogeneous multilinear maps (`HolFol.cochains`), and not only
the sums of products of functions and linear functionals. If `𝓦` satisfies the hypotheses on `𝓜`, as
in the paper, then there is no difference (`HolFol.CEAlg.subalgebra_eq_top`). For other modules `𝓦`,
for example of infinite rank or with elements of degree zero, there can be more cochains.

The result is the case without parameters of the reduced polynomial dictionary in the paper on
global `L∞`-algebroid resolutions. In the paper the homomorphisms have to be pointed. Without
parameters this condition is always satisfied (`HolFol.CdgaHom.IsOver.ceAug_comp`).

* `HolFol.cePull_injective`: an `L∞`-morphism to a projective module is determined by the pull-back
  of cochains. This needs no hypothesis on the ranks and the degrees. The same holds for graded
  projective modules over an arbitrary commutative dg algebra
  (`HolFol.cePull_injective_of_dualBasis`).
* `HolFol.exists_cePull_eq`: a homomorphism of dg algebras which is the identity on functions is the
  pull-back along an `L∞`-morphism.
* `HolFol.cePullEquiv`: **the dictionary**, the bijection `F ↦ cePull F` from the `L∞`-morphisms
  onto the homomorphisms of dg algebras which are the identity on functions. It is compatible with
  identities (`HolFol.cePullEquiv_symm_id`) and compositions (`HolFol.cePullEquiv_symm_comp`).
* `HolFol.LInfAlgebroidCat.existsUnique_cePull_eq` states the result for objects `X` and `Y` of the
  category of `L∞`-algebroids over `A`. Here and in the next item `k` is a field of characteristic
  zero.
* `HolFol.LInfAlgebroidCat.nonempty_iso_iff`: let the modules of both objects `X` and `Y` be
  projective, zero in all degrees `i ≥ 0`, and finitely generated in each degree. Then `X` and `Y`
  are isomorphic in this category if and only if there are mutually inverse homomorphisms between
  their Chevalley–Eilenberg algebras which are the identity on functions.

**The proof.** Let `φ` be a homomorphism from the Chevalley–Eilenberg algebra of `t` to that of `s`
which is the identity on functions. A linear functional `ξ` on `𝓜` gives the cochain `ξ ∘ letter`,
and `φ` sends it to a cochain on `𝓦`. This cochain depends `A`-linearly on `ξ`. So finite projective
duality in each degree gives a multilinear map `F` from the words of `𝓦` to `𝓜` with
`ξ (F c) = φ (ξ ∘ letter) c` for all `ξ` (`HolFol.exists_taylor`). If `e_j`, `e^j` is a finite dual
basis of the part of `𝓜` whose degree is the degree of `c`, then
`F c = ∑ j, φ (e^j ∘ letter) c • e_j`. The pull-back of cochains along `F` is a homomorphism of
algebras (`HolFol.CEAlg.pull`) which agrees with `φ` on functions and on linear functionals. These
generate the Chevalley–Eilenberg algebra (`HolFol.CEAlg.subalgebra_eq_top`), so it is equal to `φ`.
Because `φ` commutes with the differentials of functions and of linear functionals, `F` is
compatible with the anchors and with the brackets (`HolFol.LInfHom.ofPull`).

The hypothesis of finite generation cannot be omitted. For example, let `A = k` be a field, and let
`𝓜` be a vector space `M` of infinite dimension in degree `-1`, without brackets. If `𝓦` is the
vector space `k` in degree `-1`, then an `L∞`-morphism is an element of `M`, and a homomorphism is a
linear form on the dual space of `M`, which need not be the evaluation at an element of `M`.

**Extensions of the base.** The statements about the pull-back along Taylor coefficients hold over
an arbitrary commutative dg algebra. The construction of Taylor coefficients is carried out for
modules over an extension of `A` whose elements have degrees between `0` and a number `N`, for
example over the tensor product of `A` with an algebra of parameters
(`HolFol.exists_taylor_of_extension`).
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct CEAlg

/-! ### The pull-back along Taylor coefficients -/

section PullBack

variable {k A W M : Type*} [CommRing k] [Algebra ℚ k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
  [AddCommGroup W] [Module k W] [Module A W] {𝓦 : GrModule 𝓐 W}
  [AddCommGroup M] [Module k M] [Module A M] {𝓜 : GrModule 𝓐 M} {n : ℤ}
  {F : GSym 𝓦.gr →ₗ[k] M} (hF : IsHomog (GSym.gr 𝓦.gr) 𝓜.gr 0 F) (hF1 : F 1 = 0)
  (hF' : IsLin 𝓦 0 F)

/-- The composition with the map of coalgebras which is given by the Taylor coefficients `F`, as a
linear map between the modules of cochains of degree `n`. -/
noncomputable def pullCochains (n : ℤ) : cochains 𝓜 n →ₗ[k] cochains 𝓦 n :=
  (LinearMap.lcomp k A (expo (ℳ := 𝓜.gr) F)).restrict fun _ ↦ comp_expo_mem_cochains hF hF1 hF'

/-- **The pull-back of cochains along Taylor coefficients, as a homomorphism of algebras.** Let `F`
be a family of Taylor coefficients: a multilinear map of degree zero from the words of `𝓦` to `𝓜`
which vanishes on the empty word. The pull-back sends a cochain on `𝓜` to its composition with the
map of coalgebras which is given by `F`. It respects the products. The differentials are not
considered here, because `F` need not be an `L∞`-morphism; see `LInfHom.ofPull`. -/
noncomputable def CEAlg.pull : CEAlg 𝓜 →ₐ[k] CEAlg 𝓦 :=
  .ofLinearMap (gradedMap (pullCochains hF hF1 hF'))
    ((gradedMap_ofCochain (pullCochains hF hF1 hF') _).trans
      (congrArg (ofCochain 0) (Subtype.ext (constCochain_comp_expo hF hF1 1)))) <|
    (LinearMap.map_mul_iff _).2 <| hom_ext fun n φ ↦ hom_ext fun m ψ ↦ by
      change gradedMap (pullCochains hF hF1 hF') (ofCochain n φ * ofCochain m ψ) =
        gradedMap (pullCochains hF hF1 hF') (ofCochain n φ) *
          gradedMap (pullCochains hF hF1 hF') (ofCochain m ψ)
      rw [ofCochain_mul_ofCochain, gradedMap_ofCochain, gradedMap_ofCochain, gradedMap_ofCochain,
        ofCochain_mul_ofCochain]
      exact congrArg _ (Subtype.ext (cup_comp_expo hF hF1 m φ ψ).symm)

/-- The pull-back of a cochain `φ` is `φ ∘ₗ expo F`. -/
theorem CEAlg.pull_ofCochain (φ : cochains 𝓜 n) : pull hF hF1 hF' (ofCochain n φ) =
    ofCochain n ⟨φ ∘ₗ expo (ℳ := 𝓜.gr) F, comp_expo_mem_cochains hF hF1 hF' φ.2⟩ :=
  gradedMap_ofCochain _ φ

section Criterion

variable {s : PreLInfAlgebroid 𝓦} {t : PreLInfAlgebroid 𝓜}

include hF hF1 in
/-- Suppose that the Taylor coefficients `F` are compatible with the anchors, and that the pull-back
along `F` commutes with the differentials of the linear cochain which is given by `α : M → A`. Then
`α` has the same value on both sides of the equation `q (expo F c) = F (coder q c)` for
`L∞`-morphisms. -/
theorem apply_q_expo_eq (hQ : ∀ a c, s.Q a c = t.Q a (expo (ℳ := 𝓜.gr) F c)) {α : M →ₗ[k] A}
    (h : s.ceD n ((α ∘ₗ letter 𝓜.gr) ∘ₗ expo (ℳ := 𝓜.gr) F) =
      t.ceD n (α ∘ₗ letter 𝓜.gr) ∘ₗ expo (ℳ := 𝓜.gr) F) (c : GSym 𝓦.gr) :
    α (t.q (expo (ℳ := 𝓜.gr) F c)) = α (F (coder s.q c)) := by
  have h₁ : ins (α ∘ₗ letter 𝓜.gr) t.Q (expo (ℳ := 𝓜.gr) F c) =
      ins ((α ∘ₗ letter 𝓜.gr) ∘ₗ expo (ℳ := 𝓜.gr) F) s.Q c := by
    have h' : TensorProduct.lift (t.Q ∘ₗ α ∘ₗ letter 𝓜.gr) ∘ₗ
        TensorProduct.map (expo (ℳ := 𝓜.gr) F) (expo (ℳ := 𝓜.gr) F) =
          TensorProduct.lift (s.Q ∘ₗ (α ∘ₗ letter 𝓜.gr) ∘ₗ expo (ℳ := 𝓜.gr) F) :=
      TensorProduct.ext' fun u v ↦ (hQ _ v).symm
    exact (congrArg (TensorProduct.lift (t.Q ∘ₗ α ∘ₗ letter 𝓜.gr)) (comul_expo hF hF1 c)).trans
      (LinearMap.congr_fun h' (comul c))
  have h₂ := LinearMap.congr_fun h c
  rw [LinearMap.comp_apply, s.ceD_apply, t.ceD_apply, h₁, sub_right_inj] at h₂
  have h₃ := smul_left_cancel _ h₂
  simp only [LinearMap.comp_apply, letter_expo hF hF1, letter_coder] at h₃
  exact h₃.symm

/-- **A criterion for `L∞`-morphisms.** Let `F` be a multilinear map of degree zero from the words
of `𝓦` to `𝓜` which vanishes on the empty word and is compatible with the anchors. Let
`α i : M → A` be linear maps which separate the points of `M`, and suppose that the pull-back along
`F` commutes with the differentials of the maps `α i ∘ letter`, where we use the formula of the
differential for cochains of degree `deg i`. It is not necessary to assume that `α i` is
homogeneous. Then `F` consists of the Taylor coefficients of an `L∞`-morphism. -/
def LInfHom.ofPull (hQ : ∀ a c, s.Q a c = t.Q a (expo (ℳ := 𝓜.gr) F c)) {I : Type*}
    (α : I → M →ₗ[k] A) (deg : I → ℤ) (sep : ∀ x y, (∀ i, α i x = α i y) → x = y)
    (h : ∀ i, s.ceD (deg i) ((α i ∘ₗ letter 𝓜.gr) ∘ₗ expo (ℳ := 𝓜.gr) F) =
      t.ceD (deg i) (α i ∘ₗ letter 𝓜.gr) ∘ₗ expo (ℳ := 𝓜.gr) F) : LInfHom s t where
  F := F
  F_one := hF1
  isHomog_F := hF
  isLin_F := hF'
  map_q c := sep _ _ fun i ↦ apply_q_expo_eq hF hF1 hQ (h i) c
  map_Q := hQ

end Criterion

/-! ### An `L∞`-morphism is determined by the pull-back of cochains -/

variable {s : LInfAlgebroid 𝓦} {t : LInfAlgebroid 𝓜}

/-- The pull-back along an `L∞`-morphism, as a homomorphism of algebras, is the pull-back along its
Taylor coefficients. -/
theorem cePull_toAlgHom (F : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid) :
    (cePull F).toAlgHom = CEAlg.pull F.isHomog_F F.F_one F.isLin_F := rfl

/-- Let `α i : M → A` be linear maps which separate the points of `M` and for which `α i ∘ letter`
is a cochain of degree `deg i`. Then two `L∞`-morphisms are equal if the pull-backs of these
cochains are equal. -/
theorem LInfHom.ext_of_cePull {F G : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid}
    {I : Type*} (α : I → M →ₗ[k] A) (deg : I → ℤ) (sep : ∀ x y, (∀ i, α i x = α i y) → x = y)
    (hα : ∀ i, α i ∘ₗ letter 𝓜.gr ∈ cochains 𝓜 (deg i))
    (h : ∀ i, (cePull F).toAlgHom (ofCochain (deg i) ⟨_, hα i⟩) =
      (cePull G).toAlgHom (ofCochain (deg i) ⟨_, hα i⟩)) : F = G :=
  LInfHom.ext <| LinearMap.ext fun c ↦ sep _ _ fun i ↦ by
    have h' := h i
    rw [cePull_ofCochain, cePull_ofCochain] at h'
    have h₁ := LinearMap.congr_fun (congrArg Subtype.val (ofCochain_injective _ h')) c
    change α i (letter 𝓜.gr (expo F.F c)) = α i (letter 𝓜.gr (expo G.F c)) at h₁
    rwa [letter_expo F.isHomog_F F.F_one, letter_expo G.isHomog_F G.F_one] at h₁

/-- Over an arbitrary commutative dg algebra an `L∞`-morphism to a graded projective module is
determined by the pull-back of cochains. -/
theorem cePull_injective_of_dualBasis [IsScalarTower k A M] (𝓔 : DualBasis 𝓜) :
    Function.Injective (cePull (s := s) (t := t)) := fun F G h ↦
  LInfHom.ext_of_cePull 𝓔.gradedCoord (fun i ↦ -𝓔.deg i)
    (fun x y h ↦ sub_eq_zero.1 <| 𝓔.eq_zero_of_gradedCoord fun i ↦ by rw [map_sub, h i, sub_self])
    (fun i ↦ ⟨by
      have h := (𝓔.isHomog_gradedCoord i).comp isHomog_letter
      rwa [zero_add] at h, 𝓔.isLin_gradedCoord_comp_letter i⟩) fun i ↦ by rw [h]

end PullBack

/-! ### Homomorphisms on the cochains of fixed degree -/

section OnCochains

variable {k A A' W M : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A} [Ring A']
  [Algebra k A'] {𝓐' : Cdga k A'} [AddCommGroup W] [Module k W] [Module A' W] {𝓦 : GrModule 𝓐' W}
  [AddCommGroup M] [Module k M] [Module A M] {𝓜 : GrModule 𝓐 M} {s : LInfAlgebroid 𝓦}
  {t : LInfAlgebroid 𝓜} {n : ℤ}

/-- The linear map between the modules of cochains of degree `n` which is given by a homomorphism
`φ` of dg algebras between Chevalley–Eilenberg algebras, possibly over different dg algebras. -/
noncomputable def CdgaHom.onCochains (φ : CdgaHom (ceCdga t) (ceCdga s)) (n : ℤ) :
    cochains 𝓜 n →ₗ[k] cochains 𝓦 n := component n ∘ₗ φ.toAlgHom.toLinearMap ∘ₗ ofCochain n

/-- The value of `φ` on a cochain of degree `n` is given by `onCochains`. -/
theorem CdgaHom.ofCochain_onCochains (φ : CdgaHom (ceCdga t) (ceCdga s)) (ψ : cochains 𝓜 n) :
    ofCochain n (φ.onCochains n ψ) = φ.toAlgHom (ofCochain n ψ) := by
  obtain ⟨χ, hχ⟩ := φ.map_mem (ofCochain_mem_ceCdga_gr t ψ)
  change ofCochain n (component n (φ.toAlgHom (ofCochain n ψ))) = _
  rw [← hχ, component_ofCochain]

/-- A homomorphism between Chevalley–Eilenberg algebras which is the identity on functions is linear
over the functions. -/
theorem CdgaHom.IsOver.onCochains_smul {A₀ : Type*} [CommRing A₀] [Algebra k A₀]
    {f : 𝓐.Functions A₀} {f' : 𝓐'.Functions A₀} {φ : CdgaHom (ceCdga t) (ceCdga s)}
    (hφ : φ.IsOver (f.toCE t) (f'.toCE s)) (a : A₀) (ψ : cochains 𝓜 n) :
    (φ.onCochains n ⟨f.toAlgHom a • (ψ : GSym 𝓜.gr →ₗ[k] A),
      smul_mem_cochains_of_mem_gr_zero (f.map_mem a) ψ.2⟩ : GSym 𝓦.gr →ₗ[k] A') =
        f'.toAlgHom a • (φ.onCochains n ψ : GSym 𝓦.gr →ₗ[k] A') := by
  refine congrArg Subtype.val (ofCochain_injective n (a₂ := ⟨f'.toAlgHom a • (φ.onCochains n ψ :
    GSym 𝓦.gr →ₗ[k] A'), smul_mem_cochains_of_mem_gr_zero (f'.map_mem a) (Subtype.property _)⟩) ?_)
  rw [φ.ofCochain_onCochains, ← f.toCE_mul_ofCochain t, ← f'.toCE_mul_ofCochain s,
    φ.ofCochain_onCochains, map_mul, hφ]

end OnCochains

/-! ### Taylor coefficients and linear functionals -/

section Taylor

variable {k A M : Type*} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Module A M] {𝓜 : GrModule (Cdga.ofComm k A) M} [Module.Projective A M]
  (fin : ∀ i, (𝓜.baseGr i).FG)

include fin

/-- **Taylor coefficients over an extension of the base.** Let `𝓜` be a graded projective module
over `A` which is finitely generated in each degree. Let `𝓐'` be a commutative dg algebra whose
elements have degrees between `0` and `N`, with a homomorphism `f` from `A` to its part of degree
zero. Let `𝓜'` be a graded module over `𝓐'` with a map `j : M → M'` of degree zero. Suppose that
each linear functional `ξ` of degree `n` on `𝓜` has an extension `E n ξ : M' → A'` which is linear
over `𝓐'` up to the usual sign, and that these extensions separate the points of `M'`. The example
is the extension of scalars of `𝓜` from `A` to `𝓐'`.

Let `χ n` be maps which send a linear functional of degree `n` on `𝓜` to a cochain of degree `n` on
a graded module `𝓦` over `𝓐'`, and which are linear over `A`. Then there is a multilinear map `F` of
degree zero from the words of `𝓦` to `𝓜'` with `E n ξ (F c) = χ n ξ c` for each linear functional
`ξ` of degree `n`. For an element `c` of degree `i` it is `F c = ∑ ± χ (e^l) c • j (e_l)`, where the
sum is over finite dual bases `e_l`, `e^l` of the parts of `𝓜` of degree `i - N, …, i`. -/
theorem exists_taylor_of_extension {A' W M' : Type*} [Ring A'] [Algebra k A'] {𝓐' : Cdga k A'}
    [AddCommGroup W] [Module k W] [Module A' W] {𝓦 : GrModule 𝓐' W} [AddCommGroup M']
    [Module k M'] [Module A' M'] [IsScalarTower k A' M'] {𝓜' : GrModule 𝓐' M'}
    (h₀ : 𝓐'.IsNonneg) {N : ℤ} (hN : ∀ i, N < i → 𝓐'.gr i = ⊥) (f : 𝓐'.Functions A) {j : M → M'}
    (hj : ∀ i, ∀ x ∈ 𝓜.gr i, j x ∈ 𝓜'.gr i) {E : ∀ n, linearFunctionals 𝓜 n → M' →ₗ[k] A'}
    (hE : ∀ n ξ i, ∀ a ∈ 𝓐'.gr i, ∀ y, E n ξ (a • y) = (n * i).negOnePow • a • E n ξ y)
    (hEj : ∀ n ξ x, E n ξ (j x) = f.toAlgHom ((ξ : M →ₗ[A] A) x))
    (sep : ∀ y y', (∀ n ξ, E n ξ y = E n ξ y') → y = y')
    (χ : ∀ n, linearFunctionals 𝓜 n →ₗ[k] cochains 𝓦 n)
    (hχ : ∀ n (a : A) ξ, (χ n (a • ξ) : GSym 𝓦.gr →ₗ[k] A') =
      f.toAlgHom a • (χ n ξ : GSym 𝓦.gr →ₗ[k] A')) :
    ∃ F : GSym 𝓦.gr →ₗ[k] M', IsHomog (GSym.gr 𝓦.gr) 𝓜'.gr 0 F ∧ IsLin 𝓦 0 F ∧
      ∀ n ξ c, E n ξ (F c) = (χ n ξ : GSym 𝓦.gr →ₗ[k] A') c := by
  choose r e ε he hε using fun i ↦ exists_finite_frame (fin i)
  let G (m : ℤ) (l : Fin (r m)) : GSym 𝓦.gr →ₗ[k] M' :=
    (sg 𝓐'.gr m ∘ₗ (χ (-m) (ε m l) : GSym 𝓦.gr →ₗ[k] A')).smulRight (j (e m l))
  let g (i : ℤ) : GSym 𝓦.gr →ₗ[k] M' := ∑ m ∈ Finset.Icc (i - N) i, ∑ l, G m l
  let F : GSym 𝓦.gr →ₗ[k] M' := toModule k ℤ M' (fun i ↦ g i ∘ₗ (GSym.gr 𝓦.gr i).subtype) ∘ₗ
    (decomposeLinearEquiv (GSym.gr 𝓦.gr)).toLinearMap
  have hF (i : ℤ) (c : GSym 𝓦.gr) (hc : c ∈ GSym.gr 𝓦.gr i) :
      F c = ∑ m ∈ Finset.Icc (i - N) i, ∑ l, G m l c := by
    simp only [F, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply]
    rw [decompose_of_mem (GSym.gr 𝓦.gr) hc, ← lof_eq_of k, toModule_lof]
    simp only [g, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sum_apply]
  have hG (i m : ℤ) (l : Fin (r m)) (c : GSym 𝓦.gr) (hc : c ∈ GSym.gr 𝓦.gr i) :
      (χ (-m) (ε m l) : GSym 𝓦.gr →ₗ[k] A') c ∈ 𝓐'.gr (i - m) := (χ (-m) (ε m l)).2.1 i c hc
  -- the value of a functional of degree `-m` comes from the part of degree `m` of the sum
  have hχ' (n : ℤ) (ξ : linearFunctionals 𝓜 n) (c : GSym 𝓦.gr) :
      E n ξ (F c) = (χ n ξ : GSym 𝓦.gr →ₗ[k] A') c := by
    obtain ⟨m, rfl⟩ : ∃ m, n = -m := ⟨-n, (neg_neg n).symm⟩
    refine LinearMap.congr_fun (f := E (-m) ξ ∘ₗ F) (hom_ext_of_mem
      (𝒲 := GSym.gr 𝓦.gr) fun i c hc ↦ ?_) c
    have hEG (m' : ℤ) (l : Fin (r m')) : E (-m) ξ (G m' l c) = (-m * (i - m')).negOnePow •
        (sg 𝓐'.gr m' ((χ (-m') (ε m' l) : GSym 𝓦.gr →ₗ[k] A') c) *
          f.toAlgHom ((ξ : M →ₗ[A] A) (e m' l))) :=
      (hE _ ξ _ _ (sg_mem (hG i m' l c hc) m') _).trans (by rw [hEj, smul_eq_mul])
    have h₁ (m' : ℤ) (hm : m' ≠ m) : ∑ l, E (-m) ξ (G m' l c) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        rw [hEG, ξ.2 m' (fun h ↦ hm (by rw [h, neg_neg])) _ (he m' l), map_zero, mul_zero,
          smul_zero]
    rw [LinearMap.comp_apply, hF i c hc]
    simp only [map_sum]
    by_cases hm : m ∈ Finset.Icc (i - N) i
    · rw [Finset.sum_eq_single m (fun m' _ h ↦ h₁ m' h) fun h ↦ absurd hm h]
      conv_rhs => rw [linearFunctionals_eq_sum (hε m) ξ, map_sum, Submodule.coe_sum,
        LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hEG, sg_apply (hG i m l c hc), smul_mul_assoc, negOnePow_smul_smul, hχ,
        LinearMap.smul_apply, smul_eq_mul, neg_mul, neg_add_cancel, Int.negOnePow_zero, one_smul,
        𝓐'.comm (hG i m l c hc) (f.map_mem _), mul_zero, Int.negOnePow_zero, one_smul]
    · rw [Finset.sum_eq_zero fun m' hm' ↦ h₁ m' fun h ↦ hm (h ▸ hm')]
      have h := (χ (-m) ξ).2.1 i c hc
      have h' : 𝓐'.gr (i + -m) = ⊥ := by
        rw [Finset.mem_Icc, not_and_or] at hm
        rcases hm with h | h
        exacts [hN _ (by lia), h₀ _ (by lia)]
      rw [h', Submodule.mem_bot] at h
      exact h.symm
  refine ⟨F, fun i c hc ↦ ?_, fun i a ha x c ↦ sep _ _ fun n ξ ↦ ?_, hχ'⟩
  · rw [hF i c hc]
    refine sum_mem fun m _ ↦ sum_mem fun l _ ↦ ?_
    have h := 𝓜'.smul_mem (sg_mem (hG i m l c hc) m) (hj m _ (he m l))
    rwa [sub_add_cancel, ← add_zero i] at h
  · rw [hχ', (χ n ξ).2.2 ha, zero_mul, Int.negOnePow_zero, one_smul, hE n ξ i a ha, hχ']

/-- **Taylor coefficients from their values under linear functionals.** Let `𝓜` be a graded
projective module over `A` which is finitely generated in each degree. Let `χ n` be `A`-linear maps
which send a linear functional of degree `n` on `𝓜` to a cochain of degree `n` on `𝓦`. Then there is
a multilinear map `F` of degree zero from the words of `𝓦` to `𝓜` with `ξ (F c) = χ n ξ c` for each
linear functional `ξ` of degree `n`. For an element `c` of degree `i` it is
`F c = ∑ χ (e^l) c • e_l`, where the sum is over a finite dual basis `e_l`, `e^l` of the part of `𝓜`
of degree `i`. -/
theorem exists_taylor [IsScalarTower k A M] {W : Type*} [AddCommGroup W] [Module k W] [Module A W]
    {𝓦 : GrModule (Cdga.ofComm k A) W} (χ : ∀ n, linearFunctionals 𝓜 n →ₗ[k] cochains 𝓦 n)
    (hχ : ∀ n (a : A) ξ, (χ n (a • ξ) : GSym 𝓦.gr →ₗ[k] A) = a • (χ n ξ : GSym 𝓦.gr →ₗ[k] A)) :
    ∃ F : GSym 𝓦.gr →ₗ[k] M, IsHomog (GSym.gr 𝓦.gr) 𝓜.gr 0 F ∧ IsLin 𝓦 0 F ∧
      ∀ n (ξ : linearFunctionals 𝓜 n) c,
        (ξ : M →ₗ[A] A) (F c) = (χ n ξ : GSym 𝓦.gr →ₗ[k] A) c :=
  exists_taylor_of_extension fin (Cdga.isFormAlgebra_ofComm k A).isNonneg (N := 0)
    (fun _ hi ↦ (Submodule.eq_bot_iff _).2 fun _ ha ↦ (Cdga.mem_ofComm_gr.1 ha).resolve_left hi.ne')
    (Cdga.Functions.ofComm k A) (j := id) (fun _ _ hx ↦ hx)
    (E := fun _ ξ ↦ (ξ : M →ₗ[A] A).restrictScalars k)
    (fun n ξ i a ha y ↦ (map_smul (ξ : M →ₗ[A] A) a y).trans <| by
      rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
      · rw [mul_zero, Int.negOnePow_zero, one_smul]; rfl
      · rw [zero_smul, zero_smul, smul_zero])
    (fun _ _ _ ↦ rfl) (fun _ _ h ↦ eq_of_linearFunctionals_eq (𝓜 := 𝓜) fun n ξ hξ ↦ h n ⟨ξ, hξ⟩)
    χ hχ

end Taylor

/-! ### The dictionary -/

section Dictionary

variable {k A W M : Type*} [CommRing k] [Algebra ℚ k] [CommRing A] [Algebra k A] [AddCommGroup W]
  [Module k W] [Module A W] {𝓦 : GrModule (Cdga.ofComm k A) W} [AddCommGroup M] [Module k M]
  [Module A M] [IsScalarTower k A M] {𝓜 : GrModule (Cdga.ofComm k A) M} {s : LInfAlgebroid 𝓦}
  {t : LInfAlgebroid 𝓜} [Module.Projective A M]

/-- **An `L∞`-morphism to a graded projective module is determined by the pull-back of cochains.**
There is no hypothesis on the ranks and the degrees. -/
theorem cePull_injective : Function.Injective (cePull (s := s) (t := t)) := fun F G h ↦
  LInfHom.ext_of_cePull (I := Σ n, linearFunctionals 𝓜 n)
    (fun ξ ↦ (ξ.2 : M →ₗ[A] A).restrictScalars k) (fun ξ ↦ ξ.1)
    (fun x y h ↦ eq_of_linearFunctionals_eq (𝓜 := 𝓜) fun n ξ hξ ↦ h ⟨n, ξ, hξ⟩)
    (fun ξ ↦ (linearCochain 𝓜 ξ.1 ξ.2).2) fun ξ ↦ by rw [h]

variable (neg : ∀ i, 0 ≤ i → 𝓜.gr i = ⊥) (fin : ∀ i, (𝓜.baseGr i).FG)

include neg fin in
/-- **Homomorphisms of Chevalley–Eilenberg algebras come from `L∞`-morphisms.** Let `t` be an
`L∞`-algebroid on a graded projective module `𝓜` over a commutative algebra `A` which is zero in all
degrees `i ≥ 0` and finitely generated in each degree. Then each homomorphism of dg algebras from
the Chevalley–Eilenberg algebra of `t` to the Chevalley–Eilenberg algebra of an `L∞`-algebroid `s`
over `A` which is the identity on functions is the pull-back along an `L∞`-morphism from `s`
to `t`. -/
theorem exists_cePull_eq {φ : CdgaHom (ceCdga t) (ceCdga s)}
    (hφ : φ.IsOver (ceFunctions t) (ceFunctions s)) :
    ∃ F : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid, cePull F = φ := by
  -- the Taylor coefficients
  obtain ⟨F, hF, hF', h⟩ := exists_taylor fin (fun n ↦ φ.onCochains n ∘ₗ linearCochain 𝓜 n)
    fun n a ξ ↦ CdgaHom.IsOver.onCochains_smul hφ a (linearCochain 𝓜 n ξ)
  have hF1 : F 1 = 0 := by
    have h := hF 0 1 (one_mem_wt _)
    rwa [add_zero, neg 0 le_rfl, Submodule.mem_bot] at h
  -- the pull-back along `F` is `φ`, because it agrees with `φ` on generators
  have hpull : φ.toAlgHom = pull hF hF1 hF' := by
    refine CEAlg.algHom_ext neg fin (fun a ↦ ?_) fun n ξ ↦ ?_
    · rw [pull_ofCochain]
      refine (hφ a).trans (congrArg (ofCochain 0) (Subtype.ext ?_))
      exact (constCochain_comp_expo hF hF1 a).symm
    · rw [pull_ofCochain, ← φ.ofCochain_onCochains]
      refine congrArg (ofCochain n) (Subtype.ext (LinearMap.ext fun c ↦ (h n ξ c).symm.trans ?_))
      exact congrArg (ξ : M →ₗ[A] A) (letter_expo hF hF1 c).symm
  have hψ {n : ℤ} (ψ : cochains 𝓜 n) : φ.toAlgHom (ofCochain n ψ) =
      ofCochain n ⟨ψ ∘ₗ expo (ℳ := 𝓜.gr) F, comp_expo_mem_cochains hF hF1 hF' ψ.2⟩ := by
    rw [hpull, pull_ofCochain]
  -- so the pull-back along `F` commutes with the differentials
  have hd {n : ℤ} (ψ : cochains 𝓜 n) :
      s.ceD n (ψ ∘ₗ expo (ℳ := 𝓜.gr) F) = t.ceD n ψ ∘ₗ expo (ℳ := 𝓜.gr) F := by
    have h := φ.map_d (ofCochain n ψ)
    rw [hψ, ceCdga_d_ofCochain, ceCdga_d_ofCochain, hψ] at h
    exact (congrArg Subtype.val (ofCochain_injective (n + 1) h)).symm
  refine ⟨.ofPull hF hF1 hF' (fun a c ↦ ?_) (I := Σ n, linearFunctionals 𝓜 n)
    (fun ξ ↦ (ξ.2 : M →ₗ[A] A).restrictScalars k) (fun ξ ↦ ξ.1)
    (fun x y h ↦ eq_of_linearFunctionals_eq (𝓜 := 𝓜) fun n ξ hξ ↦ h ⟨n, ξ, hξ⟩)
    fun ξ ↦ hd (linearCochain 𝓜 ξ.1 ξ.2), ?_⟩
  · have h := hd ⟨constCochain 𝓜.gr a, constCochain_mem_cochains (Cdga.mem_ofComm_gr_zero a)⟩
    change s.ceD 0 (constCochain 𝓜.gr a ∘ₗ expo (ℳ := 𝓜.gr) F) =
      t.ceD 0 (constCochain 𝓜.gr a) ∘ₗ _ at h
    rw [constCochain_comp_expo hF hF1, s.ceD_const, t.ceD_const] at h
    exact LinearMap.congr_fun h c
  · exact ceCdga_hom_ext fun n ψ ↦ (cePull_ofCochain _ ψ).trans (hψ ψ).symm

/-- **The dictionary between `L∞`-morphisms and homomorphisms of Chevalley–Eilenberg algebras.** Let
`s` and `t` be `L∞`-algebroids over a commutative algebra `A`. Let the module `𝓜` of `t` be
projective, zero in all degrees `i ≥ 0`, and finitely generated in each degree. Then the pull-back
of cochains is a bijection from the `L∞`-morphisms from `s` to `t` onto the homomorphisms of dg
algebras from the Chevalley–Eilenberg algebra of `t` to the Chevalley–Eilenberg algebra of `s` which
are the identity on functions. -/
noncomputable def cePullEquiv : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid ≃
    {φ : CdgaHom (ceCdga t) (ceCdga s) // φ.IsOver (ceFunctions t) (ceFunctions s)} :=
  .ofBijective (fun F ↦ ⟨cePull F, cePull_isOver F⟩)
    ⟨fun _ _ h ↦ cePull_injective (congrArg Subtype.val h),
      fun φ ↦ (exists_cePull_eq neg fin φ.2).imp fun _ h ↦ Subtype.ext h⟩

/-- The homomorphism which belongs to an `L∞`-morphism is the pull-back of cochains. -/
@[simp]
theorem coe_cePullEquiv (F : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid) :
    (cePullEquiv neg fin F : CdgaHom (ceCdga t) (ceCdga s)) = cePull F := rfl

/-- The pull-back along the `L∞`-morphism which belongs to a homomorphism is this homomorphism. -/
@[simp]
theorem cePull_cePullEquiv_symm
    (φ : {φ : CdgaHom (ceCdga t) (ceCdga s) // φ.IsOver (ceFunctions t) (ceFunctions s)}) :
    cePull ((cePullEquiv neg fin).symm φ) = φ :=
  congrArg Subtype.val ((cePullEquiv neg fin).apply_symm_apply φ)

/-- The identity of the Chevalley–Eilenberg algebra belongs to the identity. -/
theorem cePullEquiv_symm_id :
    (cePullEquiv neg fin).symm ⟨.id (ceCdga t), CdgaHom.isOver_id _⟩ = .id t.toPreLInfAlgebroid :=
  (Equiv.symm_apply_eq _).2 (Subtype.ext (cePull_id t).symm)

/-- A composition of homomorphisms belongs to the composition of the `L∞`-morphisms in the opposite
order. -/
theorem cePullEquiv_symm_comp {P : Type*} [AddCommGroup P] [Module k P] [Module A P]
    [IsScalarTower k A P] {𝓟 : GrModule (Cdga.ofComm k A) P} {r : LInfAlgebroid 𝓟}
    [Module.Projective A P] (neg' : ∀ i, 0 ≤ i → 𝓟.gr i = ⊥) (fin' : ∀ i, (𝓟.baseGr i).FG)
    (φ : {φ : CdgaHom (ceCdga t) (ceCdga s) // φ.IsOver (ceFunctions t) (ceFunctions s)})
    (ψ : {ψ : CdgaHom (ceCdga r) (ceCdga t) // ψ.IsOver (ceFunctions r) (ceFunctions t)}) :
    (cePullEquiv neg' fin').symm ⟨φ.1.comp ψ.1, φ.2.comp ψ.2⟩ =
      ((cePullEquiv neg' fin').symm ψ).comp ((cePullEquiv neg fin).symm φ) :=
  (Equiv.symm_apply_eq _).2 <| Subtype.ext <| by
    rw [coe_cePullEquiv, cePull_comp, cePull_cePullEquiv_symm, cePull_cePullEquiv_symm]

end Dictionary

/-! ### The dictionary for objects of the category -/

universe u

namespace LInfAlgebroidCat

open CategoryTheory

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
  {X Y : LInfAlgebroidCat (Cdga.ofComm k A)}

/-- **The dictionary for objects of the category.** Let `k` be a field of characteristic zero, let
`X` and `Y` be `L∞`-algebroids over a commutative `k`-algebra `A`, and let `Y` be projective, in
negative degrees and finitely generated in each degree. Then for each homomorphism of dg algebras
from the Chevalley–Eilenberg algebra of `Y` to that of `X` which is the identity on functions there
is exactly one `L∞`-morphism from `X` to `Y` which induces it. -/
theorem existsUnique_cePull_eq [Module.Projective A Y.carrier] (hY : Y.IsConnective)
    (hY' : Y.IsDegreewiseFinite) {φ : CdgaHom (ceCdga Y.str) (ceCdga X.str)}
    (hφ : φ.IsOver (ceFunctions Y.str) (ceFunctions X.str)) : ∃! F : X ⟶ Y, cePull F = φ := by
  obtain ⟨F, hF⟩ := exists_cePull_eq hY hY' hφ
  exact ⟨F, hF, fun G hG ↦ cePull_injective (hG.trans hF.symm)⟩

/-- **Isomorphisms and Chevalley–Eilenberg algebras.** Let `k` be a field of characteristic zero,
and let `X` and `Y` be `L∞`-algebroids over a commutative `k`-algebra `A` which are projective, in
negative degrees and finitely generated in each degree. Then `X` and `Y` are isomorphic if and only
if there are mutually inverse homomorphisms of dg algebras between their Chevalley–Eilenberg
algebras which are the identity on functions. It is enough to require this condition for one of the
two homomorphisms, because then it also holds for its inverse. -/
theorem nonempty_iso_iff [Module.Projective A X.carrier] [Module.Projective A Y.carrier]
    (hX : X.IsConnective) (hX' : X.IsDegreewiseFinite) (hY : Y.IsConnective)
    (hY' : Y.IsDegreewiseFinite) : Nonempty (X ≅ Y) ↔
      ∃ (φ : CdgaHom (ceCdga Y.str) (ceCdga X.str)) (ψ : CdgaHom (ceCdga X.str) (ceCdga Y.str)),
        φ.IsOver (ceFunctions Y.str) (ceFunctions X.str) ∧
        φ.comp ψ = .id (ceCdga X.str) ∧ ψ.comp φ = .id (ceCdga Y.str) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨cePull e.hom, cePull e.inv, cePull_isOver _, ?_, ?_⟩
    · exact (cePull_comp e.inv e.hom).symm.trans <|
        (congrArg cePull e.hom_inv_id).trans (cePull_id _)
    · exact (cePull_comp e.hom e.inv).symm.trans <|
        (congrArg cePull e.inv_hom_id).trans (cePull_id _)
  · rintro ⟨φ, ψ, hφ, h, h'⟩
    have hψ : ψ.IsOver (ceFunctions X.str) (ceFunctions Y.str) := fun a ↦ by
      rw [← hφ a]
      exact congrArg (fun χ : CdgaHom (ceCdga Y.str) (ceCdga Y.str) ↦
        χ.toAlgHom ((ceFunctions Y.str).toAlgHom a)) h'
    obtain ⟨F, rfl⟩ := exists_cePull_eq hY hY' hφ
    obtain ⟨G, rfl⟩ := exists_cePull_eq hX hX' hψ
    exact ⟨{
      hom := F
      inv := G
      hom_inv_id := cePull_injective ((cePull_comp G F).trans (h.trans (cePull_id _).symm))
      inv_hom_id := cePull_injective ((cePull_comp F G).trans (h'.trans (cePull_id _).symm)) }⟩

end LInfAlgebroidCat

end HolFol
