module

public import HolFol.PolynomialDictionary

/-!
# Families of cochains and the tensor product

Let `𝓑` be a commutative dg algebra of parameters, for example the polynomial forms on a simplex,
and let `s` be an `L∞`-algebroid on a dg module `𝓦` over a commutative dg algebra `𝓐`. There are two
algebras of families of cochains on `s` with the parameters `𝓑`.

* The tensor product of `𝓑` and the Chevalley–Eilenberg algebra of `s`. Its elements are the finite
  sums of products `b ⊗ φ` of a parameter `b` and a cochain `φ`.
* The Chevalley–Eilenberg algebra of the scalar extension `𝓑 ⊗ s`. Its elements of degree `n` are
  all cochains of degree `n` on `s` with values in `𝓑 ⊗ 𝓐` (`HolFol.cochainsTensorEquiv`).

The paper on global `L∞`-algebroid resolutions uses the tensor product. The mapping spaces of
`L∞`-algebroids lead to the second algebra, because their simplices are `L∞`-morphisms between
scalar extensions. We compare the two algebras, and we prove the dictionary between `L∞`-morphisms
with polynomial parameters and pointed homomorphisms of dg algebras in the form of the paper.

**Homomorphisms from a tensor product.**

* `HolFol.CdgaHom.eq_tensorLift_iff`: homomorphisms `φ` from `𝓑` and `ψ` from `𝓐` to a commutative
  dg algebra `𝓒` give the homomorphism `b ⊗ a ↦ φ b * ψ a` from `𝓑 ⊗ 𝓐` to `𝓒`
  (`HolFol.CdgaHom.tensorLift`). It is the only one with the restrictions `φ` and `ψ` to the two
  factors.
* `HolFol.CdgaHom.lTensor`, `HolFol.CdgaHom.inverse`: the homomorphism `b ⊗ a ↦ b ⊗ ψ a`, and the
  inverse of a bijective homomorphism.

**The comparison homomorphism.**

* `HolFol.ceParam`: the homomorphism of dg algebras from `𝓑` to the cochains on `𝓑 ⊗ s` which sends
  a parameter `b` to the constant cochain `b ⊗ 1`.
* `HolFol.ceTensor`: the homomorphism of dg algebras from the tensor product to the cochains on
  `𝓑 ⊗ s` which sends `b ⊗ φ` to the product of the parameter `b` and the constant family of `φ`.
  This is the family with the value `b ⊗ φ c` on the words `c` of `𝓦` (`HolFol.atWord_ceTensor`).
* `HolFol.ceTensor_injective`: the comparison homomorphism is injective if `𝓑` is a projective
  module over the base ring `k`, for example if `k` is a field.
* `HolFol.ceTensor_surjective_of_hasNegGenerators`, `HolFol.ceTensor_bijective_of_hasNegGenerators`:
  let `𝓑` be a projective module over `k`, and let `𝓐` and `𝓑` have no elements of negative degree.
  If `𝓦` is generated over `𝓐` by elements of negative degree, finitely many in each degree
  (`HolFol.GrModule.HasNegGenerators`), then the comparison homomorphism is bijective.
* `HolFol.ceTensor_surjective`, `HolFol.ceTensor_bijective`: the case of a commutative algebra
  `𝓐 = A` in degree zero. Here the condition on `𝓦` is that `𝓦` is zero in all degrees `i ≥ 0` and
  finitely generated in each degree.
* `HolFol.ceTensor_bijective_formCdga`: the polynomial forms on a simplex as parameters, over a
  commutative ring `k` which contains the rational numbers. They are a projective module over `k`
  (`HolFol.projective_form`).

For the surjectivity we take the coordinates of a family `f` of degree `n` with respect to a dual
basis of `𝓑` which consists of homogeneous elements. The coordinate at an element of degree `j ≥ 0`
is a cochain of degree `n - j` on `s`. The family `f` is the sum of the products of the elements of
the dual basis with the coordinates, if only finitely many coordinates are different from zero. This
is true for the following reasons. The values of a cochain of degree at most `n` on the products of
generators of total degree less than `-n` have negative degree, so they are zero. Therefore such a
cochain is determined by its values on finitely many words (`HolFol.exists_finite_words`), and each
value of `f` has only finitely many coordinates.

Without the finiteness of `𝓦` the theorem is false. For example, let `k` be a field, let `A = k`,
let `𝓦` be a vector space of infinite dimension in degree `-1`, and let `𝓑` be an algebra of
infinite dimension in degree zero. Then the families of degree one are the linear maps from `𝓦` to
`𝓑`, and only the linear maps of finite rank belong to the image of the comparison homomorphism.

The theorem is also false for algebras `𝓑` which are not projective over `k`. For example, let
`A = k` be the ring of polynomials in one variable `t` over the rational numbers, and let `𝓦` be the
module `k / (t)` in degree `-1`. Let `𝓑` be the algebra `k ⊕ k / (t)` in degree zero, where the
product of two elements of the second summand is zero. Every linear map from `k / (t)` to `k` is
zero, so the tensor product is zero in degree one. But the inclusion of the second summand of `𝓑` is
a family of degree one which is different from zero.

**Compatibilities.** The comparison homomorphism identifies the following homomorphisms.

* `HolFol.ceTensor_comp_inclA`: the constant family of `φ` is `1 ⊗ φ`.
* `HolFol.ceAug_comp_ceTensor`: the augmentation of the families is `1 ⊗ ε`, where `ε` is the
  augmentation of the Chevalley–Eilenberg algebra of `s`.
* `HolFol.ceParamMap_comp_ceTensor`: the change of parameters along `ψ` is `ψ ⊗ 1`.
* `HolFol.ceEval_comp_ceTensor`: the value of a family at a point `ε` of the parameters is given by
  the homomorphism `b ⊗ φ ↦ ε b • φ`.
* `HolFol.cePull_comp_ceParam`, `HolFol.cePull_comp_ceTensor`: the pull-back along an `L∞`-morphism
  `K` with the parameters `𝓑` is the identity on the parameters, and it sends `b ⊗ φ` to the product
  of `b` and `HolFol.ceFamily K φ`. Here `k` contains the rational numbers.

**The polynomial dictionary.** Let `k` be a commutative ring which contains the rational numbers.
Let the degrees of the elements of `𝓑` lie between `0` and a number `N`, and let `𝓑` be a projective
module over `k`, for example because `k` is a field. Let `s` and `t` be `L∞`-algebroids over the
commutative algebra `A` which are zero in all degrees `i ≥ 0` and finitely generated in each degree,
and let `t` be projective.

* `HolFol.ceFamilyEquivTensor`: the `L∞`-morphisms from `s` to `t` with the parameters `𝓑` are the
  homomorphisms `H` of dg algebras from the Chevalley–Eilenberg algebra of `t` to the tensor product
  of `𝓑` and the Chevalley–Eilenberg algebra of `s` with `H a = 1 ⊗ a` for all functions `a` and
  `(1 ⊗ ε) H = ι ε`. Here `ι` is the inclusion `a ↦ 1 ⊗ a` of `A` into `𝓑 ⊗ A`. The composition of
  `L∞`-morphisms is the composition of homomorphisms together with the multiplication of the
  parameters (`HolFol.ceFamilyEquivTensor_comp`), and the identity corresponds to the homomorphism
  `x ↦ 1 ⊗ x` (`HolFol.ceFamilyEquivTensor_id`).

Now let `k` be a field of characteristic zero, and let the parameters be the polynomial forms on the
simplices.

* `HolFol.polyTensorSSet`: the simplicial set of the homomorphisms `H` with these parameters.
* `HolFol.LInfAlgebroidCat.mapSSetIsoTensor`, `HolFol.LInfAlgebroidCat.mapPolyIsoTensor`: the two
  models of the mapping space from `s` to `t` are isomorphic to this simplicial set. The value of
  the homomorphism on a cochain is given by `HolFol.LInfAlgebroidCat.atWord_mapPolyIsoTensor`. The
  identities and the compositions of the simplicial category of `L∞`-algebroids correspond to the
  homomorphisms `x ↦ 1 ⊗ x` and to the compositions of homomorphisms
  (`HolFol.LInfAlgebroidCat.mapSSetIsoTensor_eId`,
  `HolFol.LInfAlgebroidCat.mapSSetIsoTensor_sHomComp`).
* `HolFol.LInfAlgebroidCat.JoinedByCylinder`,
  `HolFol.LInfAlgebroidCat.nonempty_edge_iff_joinedByCylinder`: two morphisms are joined by an edge
  of the mapping space if and only if they are joined by a pointed polynomial cylinder. This is a
  homomorphism `H` for the forms on the interval, and its values at the end points are the
  pull-backs of cochains along the two morphisms.

**Order of the factors.** In the paper the parameters are the right factor of the tensor product.
The comparison map `ℰ` of the paper sends `φ ⊗ b` to the family with the values
`(-1) ^ (p * j) φ c ⊗ b`, where `p` is the degree of `φ` and `j` is the degree of `b`. The symmetry
`φ ⊗ b ↦ (-1) ^ (p * j) b ⊗ φ` of the tensor product identifies it with `HolFol.ceTensor`, and the
condition `(ε ⊗ id) H = ι ε` of the paper with `(1 ⊗ ε) H = ι ε`.
-/

@[expose] public section

universe u

namespace HolFol

open DirectSum GSym TensorProduct CEAlg

/-! ### Homomorphisms from a tensor product of dg algebras -/

section TensorHoms

variable {k A A' A'' B B' B'' C D : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring A']
  [Algebra k A'] [Ring A''] [Algebra k A''] [Ring B] [Algebra k B] [Ring B'] [Algebra k B']
  [Ring B''] [Algebra k B''] [Ring C] [Algebra k C] [Ring D] [Algebra k D] {𝓑 : Cdga k B}
  {𝓑' : Cdga k B'} {𝓑'' : Cdga k B''} {𝓐 : Cdga k A} {𝓐' : Cdga k A'} {𝓐'' : Cdga k A''}
  {𝓒 : Cdga k C} {𝓓 : Cdga k D}

namespace CdgaHom

theorem congr_apply {φ ψ : CdgaHom 𝓑 𝓒} (h : φ = ψ) (b : B) : φ.toAlgHom b = ψ.toAlgHom b :=
  h ▸ rfl

/-- Two homomorphisms on `𝓑` are equal if they agree on the homogeneous elements. -/
theorem ext_of_mem {f g : CdgaHom 𝓑 𝓒} (h : ∀ i, ∀ b ∈ 𝓑.gr i, f.toAlgHom b = g.toAlgHom b) :
    f = g :=
  CdgaHom.ext <| LinearMap.congr_fun (f := f.toAlgHom.toLinearMap) (g := g.toAlgHom.toLinearMap)
    (hom_ext_of_mem (𝒲 := 𝓑.gr) h)

theorem comp_assoc (χ : CdgaHom 𝓒 𝓓) (ψ : CdgaHom 𝓑 𝓒) (φ : CdgaHom 𝓐 𝓑) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := rfl

/-- An injective homomorphism can be cancelled on the left. -/
theorem cancel_left {φ : CdgaHom 𝓑 𝓒} (h : Function.Injective φ.toAlgHom) {f g : CdgaHom 𝓐 𝓑} :
    φ.comp f = φ.comp g ↔ f = g :=
  ⟨fun e ↦ CdgaHom.ext fun a ↦ h (congr_apply e a), congrArg φ.comp⟩

/-- A surjective homomorphism can be cancelled on the right. -/
theorem cancel_right {φ : CdgaHom 𝓑 𝓒} (h : Function.Surjective φ.toAlgHom) {f g : CdgaHom 𝓒 𝓓} :
    f.comp φ = g.comp φ ↔ f = g := by
  refine ⟨fun e ↦ CdgaHom.ext fun c ↦ ?_, fun e ↦ by rw [e]⟩
  obtain ⟨b, rfl⟩ := h c
  exact congr_apply e b

/-- Two homomorphisms on `𝓑 ⊗ 𝓐` are equal if they agree on the elements `b ⊗ 1` and on the elements
`1 ⊗ a`. -/
theorem tensor_hom_ext {f g : CdgaHom (𝓑.tensor 𝓐) 𝓒}
    (h : f.comp (inclB 𝓑 𝓐) = g.comp (inclB 𝓑 𝓐))
    (h' : f.comp (inclA 𝓑 𝓐) = g.comp (inclA 𝓑 𝓐)) : f = g :=
  CdgaHom.ext (AlgHom.congr_fun (GradedTensorProduct.algHom_ext 𝓑.gr 𝓐.gr
    (congrArg CdgaHom.toAlgHom h) (congrArg CdgaHom.toAlgHom h')))

theorem tensorLift_comp_inclB (φ : CdgaHom 𝓑 𝓒) (ψ : CdgaHom 𝓐 𝓒) :
    (tensorLift φ ψ).comp (inclB 𝓑 𝓐) = φ :=
  CdgaHom.ext fun b ↦ (tensorLift_tm φ ψ b 1).trans (by rw [map_one ψ.toAlgHom, mul_one])

theorem tensorLift_comp_inclA (φ : CdgaHom 𝓑 𝓒) (ψ : CdgaHom 𝓐 𝓒) :
    (tensorLift φ ψ).comp (inclA 𝓑 𝓐) = ψ :=
  CdgaHom.ext fun a ↦ (tensorLift_tm φ ψ 1 a).trans (by rw [map_one φ.toAlgHom, one_mul])

/-- **The universal property of the tensor product.** The homomorphism `b ⊗ a ↦ φ b * ψ a` is the
only homomorphism on `𝓑 ⊗ 𝓐` with the restriction `φ` to `𝓑` and the restriction `ψ` to `𝓐`. -/
theorem eq_tensorLift_iff {f : CdgaHom (𝓑.tensor 𝓐) 𝓒} {φ : CdgaHom 𝓑 𝓒} {ψ : CdgaHom 𝓐 𝓒} :
    f = tensorLift φ ψ ↔ f.comp (inclB 𝓑 𝓐) = φ ∧ f.comp (inclA 𝓑 𝓐) = ψ := by
  refine ⟨?_, fun h ↦ tensor_hom_ext (h.1.trans (tensorLift_comp_inclB φ ψ).symm)
    (h.2.trans (tensorLift_comp_inclA φ ψ).symm)⟩
  rintro rfl
  exact ⟨tensorLift_comp_inclB φ ψ, tensorLift_comp_inclA φ ψ⟩

/-- The composition of the homomorphism `b ⊗ a ↦ φ b * ψ a` with a homomorphism `χ` is the
homomorphism `b ⊗ a ↦ χ (φ b) * χ (ψ a)`. -/
theorem comp_tensorLift (χ : CdgaHom 𝓒 𝓓) (φ : CdgaHom 𝓑 𝓒) (ψ : CdgaHom 𝓐 𝓒) :
    χ.comp (tensorLift φ ψ) = tensorLift (χ.comp φ) (χ.comp ψ) :=
  eq_tensorLift_iff.2 ⟨congrArg χ.comp (tensorLift_comp_inclB φ ψ),
    congrArg χ.comp (tensorLift_comp_inclA φ ψ)⟩

/-- The homomorphism `φ ⊗ 1` sends `b ⊗ 1` to `φ b ⊗ 1`. -/
theorem tensor_comp_inclB (φ : CdgaHom 𝓑 𝓑') :
    (φ.tensor 𝓐).comp (inclB 𝓑 𝓐) = (inclB 𝓑' 𝓐).comp φ :=
  CdgaHom.ext fun b ↦ tensor_tm φ b 1

/-- The homomorphism `φ ⊗ 1` sends `1 ⊗ a` to `1 ⊗ a`. -/
theorem tensor_comp_inclA (φ : CdgaHom 𝓑 𝓑') :
    (φ.tensor 𝓐).comp (inclA 𝓑 𝓐) = inclA 𝓑' 𝓐 :=
  CdgaHom.ext fun a ↦ (tensor_tm φ 1 a).trans (by rw [map_one φ.toAlgHom]; rfl)

/-- The composition of `χ ⊗ 1` with the homomorphism `b ⊗ a ↦ φ b * ψ a` is the homomorphism
`b ⊗ a ↦ φ (χ b) * ψ a`. -/
theorem tensorLift_comp_tensor (φ : CdgaHom 𝓑' 𝓒) (ψ : CdgaHom 𝓐 𝓒) (χ : CdgaHom 𝓑 𝓑') :
    (tensorLift φ ψ).comp (χ.tensor 𝓐) = tensorLift (φ.comp χ) ψ := by
  rw [eq_tensorLift_iff, comp_assoc, comp_assoc, tensor_comp_inclB, tensor_comp_inclA,
    ← comp_assoc, tensorLift_comp_inclB, tensorLift_comp_inclA]
  exact ⟨rfl, rfl⟩

/-- The change of the left factor along the identity is the identity. -/
theorem tensor_id : (CdgaHom.id 𝓑).tensor 𝓐 = .id (𝓑.tensor 𝓐) :=
  CdgaHom.ext ParamExt.tensor_id_apply

/-- The change of the left factor is compatible with compositions. -/
theorem tensor_comp (ψ : CdgaHom 𝓑' 𝓑'') (φ : CdgaHom 𝓑 𝓑') :
    (ψ.comp φ).tensor 𝓐 = (ψ.tensor 𝓐).comp (φ.tensor 𝓐) := by
  refine tensor_hom_ext ?_ ?_
  · rw [comp_assoc, tensor_comp_inclB, tensor_comp_inclB, ← comp_assoc (ψ.tensor 𝓐),
      tensor_comp_inclB, comp_assoc]
  · rw [comp_assoc, tensor_comp_inclA, tensor_comp_inclA, tensor_comp_inclA]

variable (𝓑) in
/-- The homomorphism `1 ⊗ ψ` from `𝓑 ⊗ 𝓐` to `𝓑 ⊗ 𝓐'`, `b ⊗ a ↦ b ⊗ ψ a`. -/
noncomputable def lTensor (ψ : CdgaHom 𝓐 𝓐') : CdgaHom (𝓑.tensor 𝓐) (𝓑.tensor 𝓐') :=
  tensorLift (inclB 𝓑 𝓐') ((inclA 𝓑 𝓐').comp ψ)

theorem lTensor_tm (ψ : CdgaHom 𝓐 𝓐') (b : B) (a : A) :
    (lTensor 𝓑 ψ).toAlgHom (tm 𝓑 𝓐 b a) = tm 𝓑 𝓐' b (ψ.toAlgHom a) :=
  ParamExt.tm_one_mul_one_tm b _

theorem lTensor_comp_inclB (ψ : CdgaHom 𝓐 𝓐') :
    (lTensor 𝓑 ψ).comp (inclB 𝓑 𝓐) = inclB 𝓑 𝓐' := tensorLift_comp_inclB _ _

theorem lTensor_comp_inclA (ψ : CdgaHom 𝓐 𝓐') :
    (lTensor 𝓑 ψ).comp (inclA 𝓑 𝓐) = (inclA 𝓑 𝓐').comp ψ := tensorLift_comp_inclA _ _

/-- The composition of `1 ⊗ χ` with the homomorphism `b ⊗ a ↦ φ b * ψ a` is the homomorphism
`b ⊗ a ↦ φ b * ψ (χ a)`. -/
theorem tensorLift_comp_lTensor (φ : CdgaHom 𝓑 𝓒) (ψ : CdgaHom 𝓐' 𝓒) (χ : CdgaHom 𝓐 𝓐') :
    (tensorLift φ ψ).comp (lTensor 𝓑 χ) = tensorLift φ (ψ.comp χ) := by
  rw [lTensor, comp_tensorLift, tensorLift_comp_inclB, ← comp_assoc, tensorLift_comp_inclA]

/-- The homomorphisms `φ ⊗ 1` and `1 ⊗ ψ` commute. -/
theorem tensor_comp_lTensor (φ : CdgaHom 𝓑 𝓑') (ψ : CdgaHom 𝓐 𝓐') :
    (φ.tensor 𝓐').comp (lTensor 𝓑 ψ) = (lTensor 𝓑' ψ).comp (φ.tensor 𝓐) := by
  rw [lTensor, lTensor, comp_tensorLift, tensorLift_comp_tensor, tensor_comp_inclB, ← comp_assoc,
    tensor_comp_inclA]

/-! ### Bijective homomorphisms -/

/-- **The inverse of a bijective homomorphism of dg algebras.** -/
noncomputable def inverse (φ : CdgaHom 𝓑 𝓒) (h : Function.Bijective φ.toAlgHom) : CdgaHom 𝓒 𝓑 where
  toAlgHom := (AlgEquiv.ofBijective φ.toAlgHom h).symm
  map_mem {n c} hc := by
    obtain ⟨b, rfl⟩ := h.2 c
    have e : (AlgEquiv.ofBijective φ.toAlgHom h).symm (φ.toAlgHom b) = b :=
      (AlgEquiv.ofBijective φ.toAlgHom h).symm_apply_apply b
    have h' : φ.toAlgHom (decompose 𝓑.gr b n : B) = φ.toAlgHom b :=
      (map_decompose_of_homog (𝒳 := 𝓑.gr) (𝒴 := 𝓒.gr) (f := φ.toAlgHom.toLinearMap)
        (fun _ _ h ↦ φ.map_mem h) b n).trans (decompose_of_mem_same 𝓒.gr hc)
    change (AlgEquiv.ofBijective φ.toAlgHom h).symm (φ.toAlgHom b) ∈ 𝓑.gr n
    rw [e, ← h.1 h']
    exact Subtype.property _
  map_d c := by
    obtain ⟨b, rfl⟩ := h.2 c
    have e (b : B) : (AlgEquiv.ofBijective φ.toAlgHom h).symm (φ.toAlgHom b) = b :=
      (AlgEquiv.ofBijective φ.toAlgHom h).symm_apply_apply b
    change (AlgEquiv.ofBijective φ.toAlgHom h).symm _ =
      𝓑.d ((AlgEquiv.ofBijective φ.toAlgHom h).symm _)
    rw [← φ.map_d, e, e]

theorem comp_inverse (φ : CdgaHom 𝓑 𝓒) (h : Function.Bijective φ.toAlgHom) :
    φ.comp (φ.inverse h) = .id 𝓒 :=
  CdgaHom.ext (AlgEquiv.ofBijective φ.toAlgHom h).apply_symm_apply

theorem inverse_comp (φ : CdgaHom 𝓑 𝓒) (h : Function.Bijective φ.toAlgHom) :
    (φ.inverse h).comp φ = .id 𝓑 :=
  CdgaHom.ext (AlgEquiv.ofBijective φ.toAlgHom h).symm_apply_apply

theorem comp_inverse_comp (φ : CdgaHom 𝓑 𝓒) (h : Function.Bijective φ.toAlgHom)
    (ψ : CdgaHom 𝓐 𝓒) : φ.comp ((φ.inverse h).comp ψ) = ψ := by
  rw [← comp_assoc, comp_inverse]
  rfl

theorem inverse_comp_comp (φ : CdgaHom 𝓑 𝓒) (h : Function.Bijective φ.toAlgHom)
    (ψ : CdgaHom 𝓐 𝓑) : (φ.inverse h).comp (φ.comp ψ) = ψ := by
  rw [← comp_assoc, inverse_comp]
  rfl

end CdgaHom

end TensorHoms

/-! ### Linear maps on the factors of a tensor product -/

section Coordinates

variable {k A A' B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring A'] [Algebra k A'] [Ring B]
  [Algebra k B] {𝓑 : Cdga k B} {𝓐 : Cdga k A} {𝓐' : Cdga k A'}

variable (𝓑 𝓐 𝓐') in
/-- The linear map `b ⊗ a ↦ b ⊗ f a` from `𝓑 ⊗ 𝓐` to `𝓑 ⊗ 𝓐'`, for a linear map `f` from `𝓐` to
`𝓐'`. -/
noncomputable def tensorMapRight (f : A →ₗ[k] A') : TAlg 𝓑 𝓐 →ₗ[k] TAlg 𝓑 𝓐' :=
  (GradedTensorProduct.of k 𝓑.gr 𝓐'.gr).toLinearMap ∘ₗ LinearMap.lTensor B f ∘ₗ
    (GradedTensorProduct.of k 𝓑.gr 𝓐.gr).symm.toLinearMap

theorem tensorMapRight_tm (f : A →ₗ[k] A') (b : B) (a : A) :
    tensorMapRight 𝓑 𝓐 𝓐' f (tm 𝓑 𝓐 b a) = tm 𝓑 𝓐' b (f a) := rfl

/-- The linear map `b ⊗ a ↦ l b • a` from `𝓑 ⊗ 𝓐` to `𝓐`, for a linear form `l` on `𝓑`. If `l` is a
coordinate with respect to a dual basis of `𝓑`, then the image of `z` is the corresponding
coordinate of `z`. This is the version of `HolFol.evL` for the algebra `𝓑 ⊗ 𝓐` in place of a module
`𝓑 ⊗ 𝓦`. -/
noncomputable def coordL (l : Module.Dual k B) : TAlg 𝓑 𝓐 →ₗ[k] A :=
  TensorProduct.lift (LinearMap.lsmul k A ∘ₗ l) ∘ₗ
    (GradedTensorProduct.of k 𝓑.gr 𝓐.gr).symm.toLinearMap

theorem coordL_tm (l : Module.Dual k B) (b : B) (a : A) : coordL l (tm 𝓑 𝓐 b a) = l b • a := rfl

theorem coordL_tensorMapRight (l : Module.Dual k B) (f : A →ₗ[k] A') (z : TAlg 𝓑 𝓐) :
    coordL l (tensorMapRight 𝓑 𝓐 𝓐' f z) = f (coordL l z) :=
  LinearMap.congr_fun (f := coordL l ∘ₗ tensorMapRight 𝓑 𝓐 𝓐' f) (g := f ∘ₗ coordL l)
    (tm_ext fun _ _ b _ a _ ↦ (map_smul f (l b) a).symm) z

theorem coordL_zero : coordL (𝓑 := 𝓑) (𝓐 := 𝓐) 0 = 0 :=
  tm_ext fun _ _ _ _ a _ ↦ zero_smul k a

/-- If `l` vanishes outside of degree `j`, then the map `b ⊗ a ↦ l b • a` is linear over `𝓐` up to
the sign `(-1) ^ (i * j)` for elements of degree `i` of `𝓐`. The sign comes from the exchange of
these elements with the elements of degree `j` of `𝓑`. -/
theorem coordL_one_tm_mul {i j : ℤ} {l : Module.Dual k B} (hl : OnDeg 𝓑 j l) {a : A}
    (ha : a ∈ 𝓐.gr i) (z : TAlg 𝓑 𝓐) :
    coordL l (tm 𝓑 𝓐 1 a * z) = (i * j).negOnePow • (a * coordL l z) :=
  LinearMap.congr_fun (f := coordL l ∘ₗ tensorMulL 𝓑 𝓐 (tm 𝓑 𝓐 1 a))
    (g := (i * j).negOnePow • (LinearMap.mulLeft k a ∘ₗ coordL l)) (tm_ext fun j' _ b hb a' _ ↦ by
      rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, tensorMulL_apply,
        tm_mul_tm ha hb, map_units_smul, one_mul, coordL_tm, coordL_tm, LinearMap.mulLeft_apply,
        mul_smul_comm]
      rcases eq_or_ne j' j with rfl | hj
      · rfl
      · rw [hl j' hj b hb, zero_smul, smul_zero, smul_zero]) z

/-- If `l` vanishes outside of degree `j`, then the map `b ⊗ a ↦ l b • a` lowers the degree by
`j`. -/
theorem coordL_mem {j m : ℤ} {l : Module.Dual k B} (hl : OnDeg 𝓑 j l) {z : TAlg 𝓑 𝓐}
    (hz : z ∈ (𝓑.tensor 𝓐).gr m) : coordL l z ∈ 𝓐.gr (m - j) :=
  map_mem_of_mem_tensorGr (coordL l) _ (fun i p hip b hb a ha ↦ by
    rw [coordL_tm]
    rcases eq_or_ne i j with rfl | hi
    · rw [show m - i = p by lia]
      exact Submodule.smul_mem _ _ ha
    · rw [hl i hi b hb, zero_smul]
      exact zero_mem _) hz

/-- A graded-commutative dg algebra which is a projective module over `k` has a dual basis of
homogeneous elements and homogeneous linear forms. The elements of the dual basis are all
homogeneous elements. -/
theorem Cdga.exists_isDualBasis [Module.Projective k B] (𝓑 : Cdga k B) :
    ∃ c : (Σ j, 𝓑.gr j) → Module.Dual k B,
      (∀ l, OnDeg 𝓑 l.1 (c l)) ∧ IsDualBasis (fun l ↦ (l.2 : B)) c := by
  obtain ⟨σ, hσ, hσ'⟩ := exists_homogeneous_coord 𝓑.gr (projective_gr_of_projective 𝓑.gr)
  exact ⟨fun l ↦ FunLike.evalLinearMap k ((Σ j, 𝓑.gr j) →₀ k) l ∘ₗ σ,
    fun l i hi b hb ↦ hσ i b hb l (Ne.symm hi), fun b ↦ ⟨σ b, fun _ ↦ rfl, hσ' b⟩⟩

section DualBasis

variable {ν : Type*} {e : ν → B} {c : ν → Module.Dual k B} (h : IsDualBasis e c) (z : TAlg 𝓑 𝓐)

include h

/-- Only finitely many coordinates of an element of `𝓑 ⊗ 𝓐` with respect to a dual basis of `𝓑` are
different from zero. -/
theorem IsDualBasis.finite_coordL : {l | coordL (c l) z ≠ 0}.Finite :=
  let ⟨x, hx, _⟩ := h.exists_sum_tmul ((GradedTensorProduct.of k 𝓑.gr 𝓐.gr).symm z)
  x.support.finite_toSet.subset fun l hl ↦ Finsupp.mem_support_iff.2 ((hx l).trans_ne hl)

/-- An element of `𝓑 ⊗ 𝓐` is the sum of the products of the elements of a dual basis of `𝓑` with the
coordinates of the element. -/
theorem IsDualBasis.sum_tm_coordL {S : Finset ν} (hS : ∀ l, l ∉ S → coordL (c l) z = 0) :
    ∑ l ∈ S, tm 𝓑 𝓐 (e l) (coordL (c l) z) = z := by
  let E := GradedTensorProduct.of k 𝓑.gr 𝓐.gr
  obtain ⟨x, hx, hz⟩ := h.exists_sum_tmul (E.symm z)
  have hx' (l : ν) : x l = coordL (c l) z := hx l
  rw [Finsupp.sum_of_support_subset (s := S) _ (fun l hl ↦ by
    by_contra h'
    exact Finsupp.mem_support_iff.1 hl ((hx' l).trans (hS l h'))) _
      fun l _ ↦ TensorProduct.tmul_zero _ _] at hz
  have hz' := congrArg E hz
  rw [map_sum, E.apply_symm_apply] at hz'
  exact (Finset.sum_congr rfl fun l _ ↦ by rw [← hx']; rfl).trans hz'

variable {z} in
/-- An element of `𝓑 ⊗ 𝓐` is zero if all its coordinates with respect to a dual basis of `𝓑` are
zero. -/
theorem IsDualBasis.eq_zero_of_coordL (hz : ∀ l, coordL (c l) z = 0) : z = 0 :=
  (h.sum_tm_coordL z (S := ∅) fun l _ ↦ hz l).symm.trans Finset.sum_empty

end DualBasis

end Coordinates

/-! ### The values of cochains on a word -/

section Words

variable {k A W : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A} [AddCommGroup W]
  [Module k W] [Module A W] {𝓦 : GrModule 𝓐 W} {n : ℤ}

/-- The value of the component of degree `n` of `x` on a word of degree `i` is the part of degree
`i + n` of the value of `x`. -/
theorem CEAlg.component_apply_eq {i : ℤ} {c : GSym 𝓦.gr} (hc : c ∈ GSym.gr 𝓦.gr i) (x : CEAlg 𝓦) :
    (component n x : GSym 𝓦.gr →ₗ[k] A) c = decompose 𝓐.gr (atWord 𝓦 c x) (i + n) := by
  induction x using CEAlg.induction_on with
  | zero => rw [map_zero, map_zero, decompose_zero]; rfl
  | ofCochain m φ =>
    rw [atWord_ofCochain]
    obtain rfl | h := eq_or_ne m n
    · rw [component_ofCochain, decompose_of_mem_same _ (φ.2.1 i c hc)]
    · rw [component_ofCochain_of_ne h, decompose_of_mem_ne _ (φ.2.1 i c hc) (by lia)]
      rfl
  | add x y hx hy =>
    rw [map_add, map_add, decompose_add, DirectSum.add_apply, Submodule.coe_add, Submodule.coe_add,
      LinearMap.add_apply, hx, hy]

/-- An element of the Chevalley–Eilenberg algebra is zero if its values on all words are zero. -/
theorem CEAlg.eq_zero_of_atWord {x : CEAlg 𝓦} (h : ∀ c, atWord 𝓦 c x = 0) : x = 0 :=
  CEAlg.ext fun n ↦ Subtype.ext <| hom_ext_of_mem (𝒲 := GSym.gr 𝓦.gr) fun i c hc ↦ by
    rw [component_apply_eq hc, h, decompose_zero, map_zero]
    rfl

end Words

/-! ### The comparison homomorphism -/

section Constants

variable {k A W : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A} [AddCommGroup W]
  [Module k W] [Module A W] {n : ℤ}

/-- The constant cochains, as a linear map from `𝓐` to the Chevalley–Eilenberg algebra. An element
`a` of degree `n` is sent to the constant cochain `a` of degree `n`. -/
noncomputable def CEAlg.constLin (𝓦 : GrModule 𝓐 W) : A →ₗ[k] CEAlg 𝓦 :=
  toModule k ℤ _ (fun n ↦ ofCochain n ∘ₗ constCochains 𝓦 n) ∘ₗ
    (decomposeLinearEquiv 𝓐.gr).toLinearMap

theorem CEAlg.constLin_apply (𝓦 : GrModule 𝓐 W) {a : A} (ha : a ∈ 𝓐.gr n) : constLin 𝓦 a =
    ofCochain n ⟨constCochain 𝓦.gr a, constCochain_mem_cochains ha⟩ := by
  rw [constLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply,
    decompose_of_mem 𝓐.gr ha, ← lof_eq_of k, toModule_lof]
  rfl

/-- **The constant cochains**, as a homomorphism of algebras from `𝓐` to the Chevalley–Eilenberg
algebra. In general it does not commute with the differentials: the differential of the constant
cochain `a` is the cochain `Q a`, and its value on one letter is given by the anchor. -/
noncomputable def CEAlg.constHom (𝓦 : GrModule 𝓐 W) : A →ₐ[k] CEAlg 𝓦 :=
  .ofLinearMap (constLin 𝓦) (constLin_apply 𝓦 SetLike.GradedOne.one_mem) <|
    (LinearMap.map_mul_iff _).2 <| hom_ext_of_mem (𝒲 := 𝓐.gr) fun i a ha ↦
      hom_ext_of_mem (𝒲 := 𝓐.gr) fun j b hb ↦ by
        change constLin 𝓦 (a * b) = constLin 𝓦 a * constLin 𝓦 b
        rw [constLin_apply 𝓦 ha, constLin_apply 𝓦 hb, ofCochain_mul_ofCochain,
          constLin_apply 𝓦 (SetLike.mul_mem_graded ha hb)]
        exact congrArg (ofCochain (i + j)) (Subtype.ext (cup_constCochain_constCochain j a b).symm)

theorem CEAlg.constHom_apply (𝓦 : GrModule 𝓐 W) {a : A} (ha : a ∈ 𝓐.gr n) : constHom 𝓦 a =
    ofCochain n ⟨constCochain 𝓦.gr a, constCochain_mem_cochains ha⟩ := constLin_apply 𝓦 ha

end Constants

section Comparison

variable {k A B W : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝓐 : Cdga k A} (𝓑 : Cdga k B) [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
  {𝓦 : DGModule 𝓐 W} (s : LInfAlgebroid 𝓦.toGrModule) (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)

/-- **The parameters as families of cochains.** The homomorphism of dg algebras from `𝓑` to the
families of cochains on `s` with the parameters `𝓑` which sends `b` to the constant cochain `b ⊗ 1`
on `𝓑 ⊗ s`. It commutes with the differentials, because the anchor of `𝓑 ⊗ s` is linear over the
parameters: `Q (b ⊗ 1)` is the constant cochain `d b ⊗ 1`. -/
noncomputable def ceParam : CdgaHom 𝓑 (ceCdga (s.tensor 𝓑 hs)) where
  toAlgHom := (constHom (𝓦.toGrModule.tensor 𝓑)).comp (inclB 𝓑 𝓐).toAlgHom
  map_mem {i b} hb := (congrArg (· ∈ (ceCdga (s.tensor 𝓑 hs)).gr i)
    (constHom_apply (𝓦.toGrModule.tensor 𝓑) (ParamExt.tm_one_mem hb))).mpr (ofCochain_mem_gr _)
  map_d := LinearMap.congr_fun
    (f := (constHom (𝓦.toGrModule.tensor 𝓑)).toLinearMap ∘ₗ (tm 𝓑 𝓐).flip 1 ∘ₗ 𝓑.d)
    (g := (ceCdga (s.tensor 𝓑 hs)).d ∘ₗ (constHom (𝓦.toGrModule.tensor 𝓑)).toLinearMap ∘ₗ
      (tm 𝓑 𝓐).flip 1) <| hom_ext_of_mem (𝒲 := 𝓑.gr) fun i b hb ↦ by
      change constHom (𝓦.toGrModule.tensor 𝓑) (tm 𝓑 𝓐 (𝓑.d b) 1) =
        (ceCdga (s.tensor 𝓑 hs)).d (constHom (𝓦.toGrModule.tensor 𝓑) (tm 𝓑 𝓐 b 1))
      rw [constHom_apply _ (ParamExt.tm_one_mem hb),
        constHom_apply _ (ParamExt.tm_one_mem (𝓑.d_mem hb)),
        ceCdga_d_constCochain _ (ParamExt.tm_one_mem hb)]
      exact congrArg (ofCochain (i + 1)) (Subtype.ext (LinearMap.ext fun z ↦
        (ParamExt.tensor_Q_tm_one s hs b z).symm))

variable {𝓑} in
/-- The image of an element `b` of degree `i` is the constant cochain `b ⊗ 1` of degree `i`. -/
theorem ceParam_apply {i : ℤ} {b : B} (hb : b ∈ 𝓑.gr i) : (ceParam 𝓑 s hs).toAlgHom b =
    ofCochain i ⟨constCochain (𝓦.toGrModule.tensor 𝓑).gr (tm 𝓑 𝓐 b 1),
      constCochain_mem_cochains (ParamExt.tm_one_mem hb)⟩ :=
  constHom_apply _ (ParamExt.tm_one_mem hb)

/-- **The comparison of the tensor product with the families of cochains.** The homomorphism of dg
algebras from the tensor product of `𝓑` with the Chevalley–Eilenberg algebra of `s` to the cochains
on `𝓑 ⊗ s` which sends `b ⊗ φ` to the product of the parameter `b` with the constant family of `φ`.
This is the family with the value `b ⊗ φ c` on the words `c` of `𝓦` (`HolFol.atWord_ceTensor`). -/
noncomputable def ceTensor : CdgaHom (𝓑.tensor (ceCdga s)) (ceCdga (s.tensor 𝓑 hs)) :=
  (ceParam 𝓑 s hs).tensorLift (ceConst 𝓑 s hs)

/-- The comparison homomorphism sends `b ⊗ 1` to the parameter `b`, that is, to the constant cochain
`b ⊗ 1` on `𝓑 ⊗ s`. -/
theorem ceTensor_comp_inclB : (ceTensor 𝓑 s hs).comp (inclB 𝓑 (ceCdga s)) = ceParam 𝓑 s hs :=
  CdgaHom.tensorLift_comp_inclB _ _

/-- The comparison homomorphism sends `1 ⊗ φ` to the constant family of `φ`. -/
theorem ceTensor_comp_inclA : (ceTensor 𝓑 s hs).comp (inclA 𝓑 (ceCdga s)) = ceConst 𝓑 s hs :=
  CdgaHom.tensorLift_comp_inclA _ _

/-- The composition of the comparison homomorphism with a homomorphism `χ` on the families of
cochains is the homomorphism which sends `b ⊗ φ` to the product of the values of `χ` on the
parameter `b` and on the constant family of `φ`. -/
theorem comp_ceTensor_eq {C : Type*} [Ring C] [Algebra k C] {𝓒 : Cdga k C}
    (χ : CdgaHom (ceCdga (s.tensor 𝓑 hs)) 𝓒) : χ.comp (ceTensor 𝓑 s hs) =
      (χ.comp (ceParam 𝓑 s hs)).tensorLift (χ.comp (ceConst 𝓑 s hs)) :=
  CdgaHom.comp_tensorLift _ _ _

variable {𝓑} in
/-- Let `b` be an element of degree `i`, and let `φ` be a cochain of degree `n`. The comparison
homomorphism sends `b ⊗ φ` to the product of `b ⊗ 1` and the constant family of `φ`, which is a
cochain of degree `i + n`. -/
theorem ceTensor_tm {i n : ℤ} {b : B} (hb : b ∈ 𝓑.gr i) (φ : cochains 𝓦.toGrModule n) :
    (ceTensor 𝓑 s hs).toAlgHom (tm 𝓑 (ceCdga s) b (ofCochain n φ)) =
      ofCochain (i + n) ⟨tm 𝓑 𝓐 b 1 • (constFamily 𝓑 𝓦.toGrModule n φ :
        GSym (𝓦.toGrModule.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐),
          smul_mem_cochains (ParamExt.tm_one_mem hb) (Subtype.property _)⟩ :=
  (congrArg₂ (· * ·) (ceParam_apply s hs hb) (ceConst_ofCochain s hs φ)).trans
    (constCochain_mul_ofCochain (ParamExt.tm_one_mem hb) _)

/-- **The values of the comparison homomorphism.** The image of `b ⊗ φ` has the value `b ⊗ φ c` on
the words `c` of `𝓦`. -/
theorem atWord_ceTensor (c : GSym 𝓦.gr) (z : TAlg 𝓑 (ceCdga s)) :
    atWord (𝓦.toGrModule.tensor 𝓑) (incS 𝓑 𝓦.toGrModule c) ((ceTensor 𝓑 s hs).toAlgHom z) =
      tensorMapRight 𝓑 (ceCdga s) 𝓐 (atWord 𝓦.toGrModule c) z := by
  refine LinearMap.congr_fun
    (f := atWord (𝓦.toGrModule.tensor 𝓑) (incS 𝓑 𝓦.toGrModule c) ∘ₗ
      algHomLin (ceTensor 𝓑 s hs).toAlgHom)
    (g := tensorMapRight 𝓑 (ceCdga s) 𝓐 (atWord 𝓦.toGrModule c)) (tm_ext fun i n b hb x hx ↦ ?_) z
  obtain ⟨φ, rfl⟩ := hx
  change atWord _ _ ((ceTensor 𝓑 s hs).toAlgHom (tm 𝓑 (ceCdga s) b (ofCochain n φ))) =
    tm 𝓑 𝓐 b (atWord _ c (ofCochain n φ))
  rw [ceTensor_tm s hs hb, atWord_ofCochain, atWord_ofCochain, LinearMap.smul_apply,
    constFamily_incS, smul_eq_mul, ParamExt.tm_one_mul_one_tm]

/-- **The comparison homomorphism is injective** if `𝓑` is a projective module over `k`, for example
if `k` is a field. -/
theorem ceTensor_injective [Module.Projective k B] :
    Function.Injective (ceTensor 𝓑 s hs).toAlgHom := by
  obtain ⟨c, -, h⟩ := 𝓑.exists_isDualBasis
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ h.eq_zero_of_coordL fun l ↦
    eq_zero_of_atWord fun x ↦ ?_
  rw [← coordL_tensorMapRight (𝓐' := 𝓐), ← atWord_ceTensor 𝓑 s hs, hz, map_zero, map_zero]

end Comparison

/-! ### Surjectivity of the comparison homomorphism -/

section FiniteWords

variable {k A W : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A} [AddCommGroup W]
  [Module k W] [Module A W] {𝓦 : GrModule 𝓐 W}

/-- The graded module `𝓦` over `𝓐` *is generated by elements of negative degree, finitely many in
each degree*, if there are finite sets `E j` of elements of degree `j`, which are empty for `j ≥ 0`,
such that the union of these sets generates `𝓦` over `𝓐`. If `𝓐` is a commutative algebra in degree
zero, then this is true if `𝓦` is zero in all degrees `j ≥ 0` and finitely generated in each degree
(`HolFol.GrModule.hasNegGenerators_of_fg`). -/
def GrModule.HasNegGenerators (𝓦 : GrModule 𝓐 W) : Prop :=
  ∃ E : ℤ → Finset W, (∀ j, ∀ e ∈ E j, j < 0 ∧ e ∈ 𝓦.gr j) ∧
    Submodule.span A (⋃ j, (E j : Set W)) = ⊤

/-- Let `S` generate `𝓦` over `𝓐`. If a multilinear map vanishes on the products of the elements of
`S` with a word `c`, then it vanishes on the products of all elements of `𝓦` with `c`. -/
theorem IsLin.apply_ι_mul_eq_zero {N : Type*} [AddCommGroup N] [Module k N] [Module A N] {m : ℤ}
    {f : GSym 𝓦.gr →ₗ[k] N} (hf : IsLin 𝓦 m f) {S : Set W} (hS : Submodule.span A S = ⊤)
    {c : GSym 𝓦.gr} (h : ∀ x ∈ S, f (ι 𝓦.gr x * c) = 0) (x : W) : f (ι 𝓦.gr x * c) = 0 := by
  have hx : x ∈ Submodule.span A S := hS ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [map_zero, zero_mul, map_zero]
  | add x y _ _ hx hy => rw [map_add, add_mul, map_add, hx, hy, add_zero]
  | smul a x _ hx =>
    induction a using Decomposition.inductionOn 𝓐.gr with
    | zero => rw [zero_smul, map_zero, zero_mul, map_zero]
    | add a b ha hb => rw [add_smul, map_add, add_mul, map_add, ha, hb, add_zero]
    | homogeneous a => rw [hf a.2, hx, smul_zero, smul_zero]

/-- A cochain of negative degree is zero if `𝓐` has no elements of negative degree and `𝓦` is
generated by elements of negative degree. -/
theorem cochain_eq_zero_of_neg (h𝓐 : 𝓐.IsNonneg) (h𝓦 : 𝓦.HasNegGenerators) {m : ℤ} (hm : m < 0)
    {f : GSym 𝓦.gr →ₗ[k] A} (hf : f ∈ cochains 𝓦 m) : f = 0 := by
  obtain ⟨E, hE, hE'⟩ := h𝓦
  refine LinearMap.ext fun c ↦ ?_
  rw [LinearMap.zero_apply]
  induction c using GSym.induction generalizing m f with
  | one =>
    have h := cochain_apply_one_mem_gr ⟨f, hf⟩
    rwa [h𝓐 m hm, Submodule.mem_bot] at h
  | add c c' h h' => rw [map_add, h hm hf, h' hm hf, add_zero]
  | smul r c h => rw [map_smul, h hm hf, smul_zero]
  | mul i x _ c ih =>
    refine hf.2.apply_ι_mul_eq_zero hE' (fun e he ↦ ?_) x
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 he
    obtain ⟨hj', he'⟩ := hE j e hj
    exact ih (by lia : m + j < 0) ⟨isHomog_curry hf.1 he', hf.2.curry he'⟩

/-- **Cochains are determined by finitely many values.** Let `𝓐` have no elements of negative
degree, and let `𝓦` be generated over `𝓐` by elements of negative degree, finitely many in each
degree. Then for every `n` there are finitely many words such that every cochain of degree less than
`n` which vanishes on these words is zero. -/
theorem exists_finite_words (h𝓐 : 𝓐.IsNonneg) (h𝓦 : 𝓦.HasNegGenerators) (n : ℕ) :
    ∃ T : Finset (GSym 𝓦.gr), ∀ m : ℤ, m < n → ∀ f ∈ cochains 𝓦 m, (∀ c ∈ T, f c = 0) → f = 0 := by
  classical
  induction n with
  | zero => exact ⟨∅, fun m hm f hf _ ↦ cochain_eq_zero_of_neg h𝓐 h𝓦 (by simpa using hm) hf⟩
  | succ n ih =>
    obtain ⟨T, hT⟩ := ih
    have h𝓦' := h𝓦
    obtain ⟨E, hE, hE'⟩ := h𝓦'
    -- we take the empty word and the products of the generators of the degrees `-n, …, -1` with the
    -- words for `n`
    refine ⟨insert 1 ((Finset.Ico (-n : ℤ) 0).biUnion fun j ↦ (E j).biUnion fun e ↦
      T.image fun c ↦ ι 𝓦.gr e * c), fun m hm f hf h ↦ ?_⟩
    push_cast at hm
    refine GSym.hom_ext (h 1 (Finset.mem_insert_self _ _)) fun _ x _ c _ ↦
      hf.2.apply_ι_mul_eq_zero hE' (fun e he ↦ ?_) x
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 he
    obtain ⟨hj', he'⟩ := hE j e hj
    have hfe : GSym.curry f e ∈ cochains 𝓦 (m + j) := ⟨isHomog_curry hf.1 he', hf.2.curry he'⟩
    suffices hfe' : GSym.curry f e = 0 from LinearMap.congr_fun hfe' c
    rcases lt_or_ge j (-n) with h₁ | h₁
    · exact cochain_eq_zero_of_neg h𝓐 h𝓦 (by lia) hfe
    · exact hT _ (by lia) _ hfe fun c hc ↦ h _ <| Finset.mem_insert_of_mem <|
        Finset.mem_biUnion.2 ⟨j, Finset.mem_Ico.2 ⟨h₁, hj'⟩,
          Finset.mem_biUnion.2 ⟨e, hj, Finset.mem_image_of_mem _ hc⟩⟩

/-- Let `𝓦` be a graded module over a commutative algebra `A` in degree zero. If `𝓦` is zero in all
degrees `i ≥ 0` and finitely generated in each degree, then it is generated by elements of negative
degree, finitely many in each degree. -/
theorem GrModule.hasNegGenerators_of_fg {k A W : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup W] [Module k W] [Module A W] {𝓦 : GrModule (Cdga.ofComm k A) W}
    (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥) (fin : ∀ i, (𝓦.baseGr i).FG) : 𝓦.HasNegGenerators := by
  have h (j : ℤ) : ∃ S : Finset W, (∀ e ∈ S, j < 0 ∧ e ∈ 𝓦.gr j) ∧
      ∀ x ∈ 𝓦.gr j, x ∈ Submodule.span A (S : Set W) := by
    rcases lt_or_ge j 0 with hj | hj
    · obtain ⟨S, hS⟩ := fin j
      refine ⟨S, fun e he ↦ ⟨hj, ?_⟩, fun x hx ↦ ?_⟩
      · change e ∈ 𝓦.baseGr j
        exact hS ▸ Submodule.subset_span he
      · rw [hS]
        exact hx
    · refine ⟨∅, fun e he ↦ absurd he (Finset.notMem_empty e), fun x hx ↦ ?_⟩
      rw [neg j hj, Submodule.mem_bot] at hx
      rw [hx]
      exact zero_mem _
  choose E hE hE' using h
  refine ⟨E, hE, eq_top_iff.2 fun x _ ↦ ?_⟩
  induction x using Decomposition.inductionOn 𝓦.gr with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | homogeneous x => exact Submodule.span_mono (Set.subset_iUnion _ _) (hE' _ x x.2)

end FiniteWords

section FiniteCoordinates

variable {k A B W : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝓐 : Cdga k A} {𝓑 : Cdga k B} [AddCommGroup W] [Module k W] [Module A W] {𝓦 : GrModule 𝓐 W}
  {n : ℤ} {g : GSym 𝓦.gr →ₗ[k] TAlg 𝓑 𝓐}

/-- Let `l` be a linear form on `𝓑` which vanishes outside of degree `j`. Then the coordinate with
respect to `l` of a family of cochains of degree `n` is a cochain of degree `n - j`. -/
theorem coordL_comp_mem_cochains (hg : g ∈ paramCochains 𝓑 𝓦 n) {j : ℤ} {l : Module.Dual k B}
    (hl : OnDeg 𝓑 j l) : coordL l ∘ₗ g ∈ cochains 𝓦 (n - j) := by
  refine ⟨fun i c hc ↦ ?_, fun i a ha x c ↦ ?_⟩
  · have h := coordL_mem hl (hg.1 i c hc)
    rwa [add_sub_assoc] at h
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hg.2 i a ha, map_units_smul,
      coordL_one_tm_mul hl ha, negOnePow_smul_smul, smul_eq_mul]
    congr 1
    sign

/-- **A family of cochains has only finitely many coordinates.** Let `𝓐` and `𝓑` have no elements of
negative degree, and let `𝓦` be generated over `𝓐` by elements of negative degree, finitely many in
each degree. Then only finitely many coordinates of a family of cochains with respect to a
homogeneous dual basis of `𝓑` are different from zero. The reason is that the degrees of the
coordinates of a family of degree `n` are at most `n`, so the coordinates are determined by their
values on finitely many words. -/
theorem exists_finset_coordL_eq_zero (h𝓐 : 𝓐.IsNonneg) (h𝓦 : 𝓦.HasNegGenerators)
    (h𝓑 : 𝓑.IsNonneg) (hg : g ∈ paramCochains 𝓑 𝓦 n) {ν : Type*} {e : ν → B}
    {c : ν → Module.Dual k B} (h : IsDualBasis e c) {deg : ν → ℤ}
    (hc : ∀ l, OnDeg 𝓑 (deg l) (c l)) :
    ∃ S : Finset ν, ∀ l, l ∉ S → coordL (c l) ∘ₗ g = 0 := by
  classical
  obtain ⟨T, hT⟩ := exists_finite_words h𝓐 h𝓦 (n.toNat + 1)
  refine ⟨T.biUnion fun x ↦ (h.finite_coordL (g x)).toFinset, fun l hl ↦ ?_⟩
  rcases lt_or_ge (deg l) 0 with hl' | hl'
  · rw [(hc l).eq_zero (h𝓑 _ hl'), coordL_zero, LinearMap.zero_comp]
  · refine hT (n - deg l) (by push_cast; lia) _ (coordL_comp_mem_cochains hg (hc l)) fun x hx ↦ ?_
    by_contra h'
    exact hl (Finset.mem_biUnion.2 ⟨x, hx, (Set.Finite.mem_toFinset _).2 h'⟩)

end FiniteCoordinates

section Bijective

variable {k A B W : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝓐 : Cdga k A} {𝓑 : Cdga k B} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]

/-- A family of cochains is zero if its values on the words of `𝓦` are zero. -/
theorem CEAlg.eq_zero_of_atWord_incS {𝓦 : GrModule 𝓐 W} {x : CEAlg (𝓦.tensor 𝓑)}
    (h : ∀ c, atWord (𝓦.tensor 𝓑) (incS 𝓑 𝓦 c) x = 0) : x = 0 := by
  refine CEAlg.ext fun n ↦ Eq.trans (Subtype.ext ?_) (map_zero _).symm
  refine isLin_tensor_ext (component n x).2.2 .zero <| LinearMap.congr_fun
    (f := (component n x : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐) ∘ₗ (incS 𝓑 𝓦).toLinearMap)
    (g := 0) <| hom_ext_of_mem (𝒲 := GSym.gr 𝓦.gr) fun i c hc ↦ ?_
  have hc' : incS 𝓑 𝓦 c ∈ GSym.gr (𝓦.tensor 𝓑).gr i :=
    map_mem_wt _ (fun _ _ hx ↦ tmk_one_mem hx) _ hc
  refine (component_apply_eq hc' x).trans ?_
  rw [h, decompose_zero]
  rfl

variable [Module.Projective k B] (𝓑) {𝓦 : DGModule 𝓐 W} (s : LInfAlgebroid 𝓦.toGrModule)
  (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x) (h𝓐 : 𝓐.IsNonneg)
  (h𝓦 : 𝓦.toGrModule.HasNegGenerators) (h𝓑 : 𝓑.IsNonneg)

include h𝓐 h𝓦 h𝓑

/-- **The comparison homomorphism is surjective.** Let `k` be a commutative ring, and let `s` be an
`L∞`-algebroid on a dg module `𝓦` over a commutative dg algebra `𝓐` over `k`. Suppose that `𝓐` has
no elements of negative degree, and that `𝓦` is generated over `𝓐` by elements of negative degree,
finitely many in each degree (`HolFol.GrModule.HasNegGenerators`). Suppose that `𝓑` is a projective
module over `k` without elements of negative degree. Then every family of cochains on `s` with the
parameters `𝓑` is a finite sum of families `b ⊗ φ`. -/
theorem ceTensor_surjective_of_hasNegGenerators :
    Function.Surjective (ceTensor 𝓑 s hs).toAlgHom := by
  obtain ⟨c, hc, h⟩ := 𝓑.exists_isDualBasis
  intro x
  induction x using CEAlg.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨z, rfl⟩ := hx
    obtain ⟨z', rfl⟩ := hy
    exact ⟨z + z', map_add _ _ _⟩
  | ofCochain n f =>
    have hg := comp_incS_mem_paramCochains f.2
    obtain ⟨S, hS⟩ := exists_finset_coordL_eq_zero h𝓐 h𝓦 h𝓑 hg h hc
    refine ⟨∑ l ∈ S, tm 𝓑 (ceCdga s) l.2
      (ofCochain (n - l.1) ⟨_, coordL_comp_mem_cochains hg (hc l)⟩), ?_⟩
    refine sub_eq_zero.1 (eq_zero_of_atWord_incS fun w ↦ ?_)
    rw [map_sub, atWord_ceTensor, map_sum, atWord_ofCochain, sub_eq_zero]
    refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans
      (h.sum_tm_coordL _ fun l hl ↦ LinearMap.congr_fun (hS l hl) w)
    rw [tensorMapRight_tm, atWord_ofCochain]
    rfl

/-- **The families of cochains are the elements of the tensor product.** Let `k` be a commutative
ring, and let `s` be an `L∞`-algebroid on a dg module `𝓦` over a commutative dg algebra `𝓐` over
`k`. Suppose that `𝓐` has no elements of negative degree, and that `𝓦` is generated over `𝓐` by
elements of negative degree, finitely many in each degree (`HolFol.GrModule.HasNegGenerators`).
Suppose that `𝓑` is a projective module over `k` without elements of negative degree. Then the
comparison homomorphism `b ⊗ φ ↦ (c ↦ b ⊗ φ c)` from the tensor product of `𝓑` with the
Chevalley–Eilenberg algebra of `s` to the cochains on `𝓑 ⊗ s` is bijective. -/
theorem ceTensor_bijective_of_hasNegGenerators :
    Function.Bijective (ceTensor 𝓑 s hs).toAlgHom :=
  ⟨ceTensor_injective 𝓑 s hs, ceTensor_surjective_of_hasNegGenerators 𝓑 s hs h𝓐 h𝓦 h𝓑⟩

end Bijective

section DegreeZero

variable {k A B W : Type*} [CommRing k] [CommRing A] [Algebra k A] [Ring B] [Algebra k B]
  [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W] [Module.Projective k B]
  (𝓑 : Cdga k B) {𝓦 : DGModule (Cdga.ofComm k A) W} (s : LInfAlgebroid 𝓦.toGrModule)
  (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x) (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥)
  (fin : ∀ i, (𝓦.toGrModule.baseGr i).FG) (h𝓑 : 𝓑.IsNonneg)

include neg fin h𝓑

/-- **The comparison homomorphism is surjective, for a commutative algebra `A`.** Let `k` be a
commutative ring, and let `s` be an `L∞`-algebroid on a dg module `𝓦` over a commutative algebra `A`
over `k` in degree zero. Suppose that `𝓦` is zero in all degrees `i ≥ 0` and finitely generated in
each degree. Suppose that `𝓑` is a projective module over `k`, for example that `k` is a field, and
that `𝓑` has no elements of negative degree. Then every family of cochains on `s` with the
parameters `𝓑` is a finite sum of families `b ⊗ φ`. -/
theorem ceTensor_surjective : Function.Surjective (ceTensor 𝓑 s hs).toAlgHom :=
  ceTensor_surjective_of_hasNegGenerators 𝓑 s hs (Cdga.isFormAlgebra_ofComm k A).isNonneg
    (GrModule.hasNegGenerators_of_fg neg fin) h𝓑

/-- **The families of cochains are the elements of the tensor product, for a commutative algebra
`A`.** Let `k` be a commutative ring, and let `s` be an `L∞`-algebroid on a dg module `𝓦` over a
commutative algebra `A` over `k` in degree zero. Suppose that `𝓦` is zero in all degrees `i ≥ 0` and
finitely generated in each degree. Suppose that `𝓑` is a projective module over `k`, for example
that `k` is a field, and that `𝓑` has no elements of negative degree. Then the comparison
homomorphism `b ⊗ φ ↦ (c ↦ b ⊗ φ c)` from the tensor product of `𝓑` with the Chevalley–Eilenberg
algebra of `s` to the cochains on `𝓑 ⊗ s` is bijective. -/
theorem ceTensor_bijective : Function.Bijective (ceTensor 𝓑 s hs).toAlgHom :=
  ⟨ceTensor_injective 𝓑 s hs, ceTensor_surjective 𝓑 s hs neg fin h𝓑⟩

end DegreeZero

section Forms

variable {k : Type*} [CommRing k] [Algebra ℚ k]

/-- The graded symmetric algebra of a graded projective module over a commutative ring `k` which
contains the rational numbers is a projective module over `k`. -/
theorem GSym.projective {V : Type*} [AddCommGroup V] [Module k V] [Module.Projective k V]
    (𝒱 : ℤ → Submodule k V) [Decomposition 𝒱] : Module.Projective k (GSym 𝒱) := by
  let 𝓥 : GrModule (Cdga.ofComm k k) V :=
    { gr := 𝒱
      smul_mem := fun {i j r x} hr hx ↦ by
        rcases Cdga.mem_ofComm_gr.1 hr with rfl | rfl
        · rw [zero_add]
          exact Submodule.smul_mem _ r hx
        · rw [zero_smul]
          exact zero_mem _ }
  obtain ⟨𝓔⟩ := nonempty_dualBasis_of_projective 𝓥
  -- the identity lifts to a linear map to a free module
  obtain ⟨g, -, -, hg⟩ := exists_isLin_lift 𝓔 (𝒩 := fun _ ↦ ⊤) (𝒩' := fun _ ↦ ⊤)
    (fun _ _ ↦ trivial) (Finsupp.linearCombination k (id : GSym 𝒱 → GSym 𝒱))
    (fun _ c _ ↦ ⟨Finsupp.single c 1, trivial, by
      rw [Finsupp.linearCombination_single, one_smul, id]⟩) (m := 0) (f := .id)
    (fun _ _ _ ↦ trivial) fun i a _ x c ↦ by
      change ι 𝒱 (a • x) * c = (0 * i).negOnePow • a • (ι 𝒱 x * c)
      rw [map_smul, smul_mul_assoc, zero_mul, Int.negOnePow_zero, one_smul]
  exact .of_split g (Finsupp.linearCombination k id) (LinearMap.ext hg)

/-- The polynomial forms on a simplex are a projective module over every commutative ring `k` which
contains the rational numbers. -/
theorem projective_form (n : ℕ) : Module.Projective k (Form k n) := GSym.projective _

/-- **Families of cochains with polynomial forms as parameters.** Let `k` be a commutative ring
which contains the rational numbers, and let `s` be an `L∞`-algebroid on a dg module `𝓦` over a
commutative algebra `A` over `k` in degree zero. Suppose that `𝓦` is zero in all degrees `i ≥ 0` and
finitely generated in each degree. Then the comparison homomorphism for the polynomial forms on
`Δ ^ n` as parameters is bijective. -/
theorem ceTensor_bijective_formCdga {A W : Type*} [CommRing A] [Algebra k A] [AddCommGroup W]
    [Module k W] [Module A W] [IsScalarTower k A W] (n : ℕ) {𝓦 : DGModule (Cdga.ofComm k A) W}
    (s : LInfAlgebroid 𝓦.toGrModule) (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)
    (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥) (fin : ∀ i, (𝓦.toGrModule.baseGr i).FG) :
    Function.Bijective (ceTensor (formCdga k n) s hs).toAlgHom :=
  haveI := projective_form (k := k) n
  ceTensor_bijective (formCdga k n) s hs neg fin (formCdga_isNonneg k n)

end Forms

/-! ### Augmentations, change of parameters, points and functions -/

section Compatibility

variable {k A B B' W : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring B'] [Algebra k B'] {𝓐 : Cdga k A} (𝓑 : Cdga k B) {𝓑' : Cdga k B'} [AddCommGroup W]
  [Module k W] [Module A W] [IsScalarTower k A W] {𝓦 : DGModule 𝓐 W}
  (s : LInfAlgebroid 𝓦.toGrModule) (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)

/-- The value of a parameter `b` on the empty word is `b ⊗ 1`. -/
theorem ceAug_comp_ceParam :
    (ceAug (s.tensor 𝓑 hs)).comp (ceParam 𝓑 s hs) = inclB 𝓑 𝓐 :=
  CdgaHom.ext_of_mem fun _ _ hb ↦
    (congrArg (ceAug (s.tensor 𝓑 hs)).toAlgHom (ceParam_apply s hs hb)).trans
      ((ceAug_ofCochain _ _).trans (constCochain_apply_one (𝓦 := 𝓦.toGrModule.tensor 𝓑) _))

/-- The value of a constant family on the empty word is the constant family of the value. -/
theorem ceAug_comp_ceConst :
    (ceAug (s.tensor 𝓑 hs)).comp (ceConst 𝓑 s hs) = (inclA 𝓑 𝓐).comp (ceAug s) :=
  ceCdga_hom_ext fun n φ ↦ by
    change (ceAug (s.tensor 𝓑 hs)).toAlgHom ((ceConst 𝓑 s hs).toAlgHom (ofCochain n φ)) =
      tm 𝓑 𝓐 1 ((ceAug s).toAlgHom (ofCochain n φ))
    rw [ceConst_ofCochain, ceAug_ofCochain, ceAug_ofCochain, ← map_one (incS 𝓑 𝓦.toGrModule),
      constFamily_incS]

/-- **The augmentation of the families of cochains is `1 ⊗ ε`**, where `ε` is the augmentation of
the Chevalley–Eilenberg algebra of `s`. -/
theorem ceAug_comp_ceTensor :
    (ceAug (s.tensor 𝓑 hs)).comp (ceTensor 𝓑 s hs) = CdgaHom.lTensor 𝓑 (ceAug s) := by
  rw [comp_ceTensor_eq, ceAug_comp_ceParam, ceAug_comp_ceConst]
  rfl

variable {𝓑} in
/-- The change of parameters along `ψ` sends the parameter `b` to the parameter `ψ b`. -/
theorem ceParamMap_comp_ceParam (ψ : CdgaHom 𝓑 𝓑') :
    (ceParamMap s hs ψ).comp (ceParam 𝓑 s hs) = (ceParam 𝓑' s hs).comp ψ :=
  CdgaHom.ext_of_mem fun i b hb ↦ by
    change (ceParamMap s hs ψ).toAlgHom ((ceParam 𝓑 s hs).toAlgHom b) =
      (ceParam 𝓑' s hs).toAlgHom (ψ.toAlgHom b)
    rw [ceParam_apply s hs hb, ceParam_apply s hs (ψ.map_mem hb), ceParamMap_ofCochain]
    refine congrArg (ofCochain i) (Subtype.ext (mapFamily_eq (constCochain_mem_cochains
      (ParamExt.tm_one_mem (ψ.map_mem hb))) fun c ↦ ?_))
    rw [constCochain_apply, constCochain_apply, incS, incS, counit_map, counit_map, map_smul,
      CdgaHom.tensor_tm]

variable {𝓑} in
/-- **The change of parameters along `ψ` is `ψ ⊗ 1`.** -/
theorem ceParamMap_comp_ceTensor (ψ : CdgaHom 𝓑 𝓑') :
    (ceParamMap s hs ψ).comp (ceTensor 𝓑 s hs) =
      (ceTensor 𝓑' s hs).comp (ψ.tensor (ceCdga s)) := by
  rw [comp_ceTensor_eq, ceParamMap_comp_ceParam, ceParamMap_comp_ceConst, ceTensor,
    CdgaHom.tensorLift_comp_tensor]

variable {𝓑} in
/-- The value of the parameter `b` at the point `ε` is the constant cochain `ε b`. -/
theorem ceEval_ceParam (ε : 𝓑.Point) (b : B) :
    (ceEval s hs ε).toAlgHom ((ceParam 𝓑 s hs).toAlgHom b) =
      algebraMap k (CEAlg 𝓦.toGrModule) (ε.toAlgHom b) := by
  refine LinearMap.congr_fun
    (f := (ceEval s hs ε).toAlgHom.toLinearMap ∘ₗ (ceParam 𝓑 s hs).toAlgHom.toLinearMap)
    (g := Algebra.linearMap k (CEAlg 𝓦.toGrModule) ∘ₗ ε.toAlgHom.toLinearMap)
    (hom_ext_of_mem (𝒲 := 𝓑.gr) fun i b hb ↦ ?_) b
  change (ceEval s hs ε).toAlgHom ((ceParam 𝓑 s hs).toAlgHom b) =
    algebraMap k (CEAlg 𝓦.toGrModule) (ε.toAlgHom b)
  rw [ceParam_apply s hs hb, ceEval_ofCochain]
  have h (c : GSym 𝓦.gr) : (evalHom ε 𝓐).toAlgHom (constCochain (𝓦.toGrModule.tensor 𝓑).gr
      (tm 𝓑 𝓐 b 1) (incS 𝓑 𝓦.toGrModule c)) =
        constCochain 𝓦.gr (algebraMap k A (ε.toAlgHom b)) c := by
    rw [constCochain_apply, constCochain_apply, map_smul, incS, counit_map, evalHom_tm,
      Algebra.algebraMap_eq_smul_one]
  rcases eq_or_ne i 0 with rfl | hi
  · exact congrArg (ofCochain 0) (Subtype.ext (LinearMap.ext h))
  · rw [ε.eq_zero hi hb, map_zero]
    refine (congrArg (ofCochain i) (Subtype.ext (LinearMap.ext fun c ↦ (h c).trans ?_))).trans
      (map_zero _)
    rw [ε.eq_zero hi hb, map_zero, constCochain_apply, smul_zero]
    rfl

variable {𝓑} in
/-- **The value of the families of cochains at a point `ε` of the parameters is `ε ⊗ 1`.** -/
theorem ceEval_comp_ceTensor (ε : 𝓑.Point) :
    (ceEval s hs ε).comp (ceTensor 𝓑 s hs) = evalHom ε (ceCdga s) := by
  rw [comp_ceTensor_eq]
  refine (CdgaHom.eq_tensorLift_iff.2 ⟨CdgaHom.ext fun b ↦ ?_, CdgaHom.ext fun x ↦ ?_⟩).symm
  · exact (evalHom_tm (𝓐 := ceCdga s) ε b 1).trans ((Algebra.algebraMap_eq_smul_one _).symm.trans
      (ceEval_ceParam s hs ε b).symm)
  · exact (evalHom_tm_one (𝓐 := ceCdga s) ε x).trans (ceEval_ceConst s hs ε x).symm

/-- The comparison homomorphism is the identity on functions: it sends `1 ⊗ a` to the constant
cochain `1 ⊗ a`. -/
theorem ceTensor_isOver {A₀ : Type*} [CommRing A₀] [Algebra k A₀] (f₀ : 𝓐.Functions A₀) :
    (ceTensor 𝓑 s hs).IsOver ((f₀.toCE s).tensor 𝓑) ((f₀.tensor 𝓑).toCE (s.tensor 𝓑 hs)) :=
  fun a ↦ (CdgaHom.congr_apply (ceTensor_comp_inclA 𝓑 s hs) _).trans (ceConst_isOver s hs f₀ a)

end Compatibility

/-! ### Pull-backs along `L∞`-morphisms with parameters -/

section PullBacks

variable {k A B W M : Type*} [CommRing k] [Algebra ℚ k] [Ring A] [Algebra k A] [Ring B]
  [Algebra k B] {𝓐 : Cdga k A} {𝓑 : Cdga k B} [AddCommGroup W] [Module k W] [Module A W]
  [IsScalarTower k A W] [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  {𝓦 : DGModule 𝓐 W} {s : LInfAlgebroid 𝓦.toGrModule} {hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x}
  {𝓜 : DGModule 𝓐 M} {t : LInfAlgebroid 𝓜.toGrModule} {ht : ∀ x, t.q (ι 𝓜.gr x) = 𝓜.d x}
  (K : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (t.tensor 𝓑 ht).toPreLInfAlgebroid)

/-- **The pull-back along an `L∞`-morphism with parameters is the identity on the parameters.** -/
theorem cePull_comp_ceParam : (cePull K).comp (ceParam 𝓑 t ht) = ceParam 𝓑 s hs :=
  CdgaHom.ext_of_mem fun i b hb ↦ by
    refine (congrArg (cePull K).toAlgHom (ceParam_apply t ht hb)).trans ?_
    rw [cePull_ofCochain, ceParam_apply s hs hb]
    exact congrArg (ofCochain i) (Subtype.ext (K.constCochain_comp_expo _))

/-- **The pull-back along an `L∞`-morphism `K` with parameters in terms of its family of
pull-backs.** It sends the product of a parameter `b` and the constant family of `φ` to the product
of `b` and `ceFamily K φ`. -/
theorem cePull_comp_ceTensor :
    (cePull K).comp (ceTensor 𝓑 t ht) = (ceParam 𝓑 s hs).tensorLift (ceFamily K) := by
  rw [comp_ceTensor_eq, cePull_comp_ceParam]
  rfl

end PullBacks

/-! ### Families of homomorphisms with values in the tensor product -/

section TensorFamilies

variable {k A B W M : Type*} [CommRing k] [CommRing A] [Algebra k A] [Ring B] [Algebra k B]
  {𝓑 : Cdga k B} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
  [AddCommGroup M] [Module k M] [Module A M] {𝓦 : DGModule (Cdga.ofComm k A) W}
  {s : LInfAlgebroid 𝓦.toGrModule} {hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x}
  {𝓜 : GrModule (Cdga.ofComm k A) M} {t : LInfAlgebroid 𝓜}
  {H : CdgaHom (ceCdga t) (𝓑.tensor (ceCdga s))}

/-- A homomorphism `H` with values in the tensor product satisfies `(1 ⊗ ε) H = ι ε` if and only if
the corresponding family of homomorphisms is pointed. -/
theorem isPointedFamily_ceTensor_comp_iff : IsPointedFamily ((ceTensor 𝓑 s hs).comp H) ↔
    (CdgaHom.lTensor 𝓑 (ceAug s)).comp H = (inclA 𝓑 (Cdga.ofComm k A)).comp (ceAug t) := by
  rw [← ceAug_comp_ceTensor 𝓑 s hs]
  rfl

/-- If a homomorphism `H` with values in the tensor product satisfies `H a = 1 ⊗ a` for all
functions `a`, then the corresponding family of homomorphisms is the identity on functions. -/
theorem isOver_ceTensor_comp (h : ∀ a, H.toAlgHom ((ceFunctions t).toAlgHom a) =
      tm 𝓑 (ceCdga s) 1 ((ceFunctions s).toAlgHom a)) :
    ((ceTensor 𝓑 s hs).comp H).IsOver (ceFunctions t) (ceFamilyFunctions (s.tensor 𝓑 hs)) :=
  fun a ↦ (congrArg (ceTensor 𝓑 s hs).toAlgHom (h a)).trans (ceTensor_isOver 𝓑 s hs _ a)

/-- Suppose that the comparison homomorphism is injective. Then a homomorphism `H` with values in
the tensor product satisfies `H a = 1 ⊗ a` for all functions `a` if and only if the corresponding
family of homomorphisms is the identity on functions. -/
theorem isOver_ceTensor_comp_iff (hinj : Function.Injective (ceTensor 𝓑 s hs).toAlgHom) :
    ((ceTensor 𝓑 s hs).comp H).IsOver (ceFunctions t) (ceFamilyFunctions (s.tensor 𝓑 hs)) ↔
      ∀ a, H.toAlgHom ((ceFunctions t).toAlgHom a) =
        tm 𝓑 (ceCdga s) 1 ((ceFunctions s).toAlgHom a) :=
  ⟨fun h a ↦ hinj ((h a).trans (ceTensor_isOver 𝓑 s hs (Cdga.Functions.ofComm k A) a).symm),
    isOver_ceTensor_comp⟩

variable (t) in
/-- **Homomorphisms with values in the tensor product are families of homomorphisms.** Suppose that
the comparison homomorphism is bijective. Then the composition with it is a bijection from the
homomorphisms `H` of dg algebras from the Chevalley–Eilenberg algebra of `t` to the tensor product
of `𝓑` and the Chevalley–Eilenberg algebra of `s` with `H a = 1 ⊗ a` for all functions `a` and
`(1 ⊗ ε) H = ι ε` onto the pointed families of homomorphisms with the parameters `𝓑` which are the
identity on functions. -/
noncomputable def tensorFamilyEquiv (h : Function.Bijective (ceTensor 𝓑 s hs).toAlgHom) :
    {H : CdgaHom (ceCdga t) (𝓑.tensor (ceCdga s)) //
      (∀ a, H.toAlgHom ((ceFunctions t).toAlgHom a) =
        tm 𝓑 (ceCdga s) 1 ((ceFunctions s).toAlgHom a)) ∧
      (CdgaHom.lTensor 𝓑 (ceAug s)).comp H = (inclA 𝓑 (Cdga.ofComm k A)).comp (ceAug t)} ≃
    {H : CdgaHom (ceCdga t) (ceCdga (s.tensor 𝓑 hs)) //
      H.IsOver (ceFunctions t) (ceFamilyFunctions (s.tensor 𝓑 hs)) ∧ IsPointedFamily H} where
  toFun H := ⟨(ceTensor 𝓑 s hs).comp H.1, isOver_ceTensor_comp H.2.1,
    isPointedFamily_ceTensor_comp_iff.2 H.2.2⟩
  invFun H :=
    have e := (ceTensor 𝓑 s hs).comp_inverse_comp h H.1
    ⟨((ceTensor 𝓑 s hs).inverse h).comp H.1,
      (isOver_ceTensor_comp_iff h.1).1 (e.symm ▸ H.2.1),
      isPointedFamily_ceTensor_comp_iff.1 (e.symm ▸ H.2.2)⟩
  left_inv H := Subtype.ext ((ceTensor 𝓑 s hs).inverse_comp_comp h H.1)
  right_inv H := Subtype.ext ((ceTensor 𝓑 s hs).comp_inverse_comp h H.1)

end TensorFamilies

/-! ### The polynomial dictionary with values in the tensor product -/

section Dictionary

variable {k A B W M P : Type*} [CommRing k] [Algebra ℚ k] [CommRing A] [Algebra k A] [Ring B]
  [Algebra k B] [Module.Projective k B] {𝓑 : Cdga k B} [AddCommGroup W] [Module k W] [Module A W]
  [IsScalarTower k A W] [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  {𝓦 : DGModule (Cdga.ofComm k A) W} {𝓜 : DGModule (Cdga.ofComm k A) M}
  {s : LInfAlgebroid 𝓦.toGrModule} {hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x}
  {t : LInfAlgebroid 𝓜.toGrModule} {ht : ∀ x, t.q (ι 𝓜.gr x) = 𝓜.d x} [Module.Projective A M]
  (negW : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥) (finW : ∀ i, (𝓦.toGrModule.baseGr i).FG)
  (neg : ∀ i, 0 ≤ i → 𝓜.gr i = ⊥) (fin : ∀ i, (𝓜.toGrModule.baseGr i).FG) (h𝓑 : 𝓑.IsNonneg)
  (h𝓑' : ∃ N : ℤ, ∀ i, N < i → 𝓑.gr i = ⊥)

/-- **The polynomial dictionary with parameters, in the form of the paper.** Let `k` be a
commutative ring which contains the rational numbers. Let `s` and `t` be `L∞`-algebroids on dg
modules `𝓦` and `𝓜` over a commutative algebra `A` in degree zero. Let both modules be zero in all
degrees `i ≥ 0` and finitely generated in each degree, and let `𝓜` be projective. Let `𝓑` be an
algebra of parameters whose degrees are nonnegative and bounded, and let `𝓑` be a projective module
over `k`, for example because `k` is a field. Then the `L∞`-morphisms from `s` to `t` with the
parameters `𝓑` correspond to the homomorphisms `H` of dg algebras from the Chevalley–Eilenberg
algebra of `t` to the tensor product of `𝓑` and the Chevalley–Eilenberg algebra of `s` with the
following two properties.

* `H a = 1 ⊗ a` for all functions `a` in `A`.
* `(1 ⊗ ε) H = ι ε`. Here `ε` is the augmentation, which is the value on the empty word, and `ι` is
  the inclusion `a ↦ 1 ⊗ a` of `A` into `𝓑 ⊗ A`.

The homomorphism which belongs to `K` sends a cochain on `t` to the family of its pull-backs along
`K`, written as an element of the tensor product (`HolFol.ceTensor_comp_ceFamilyEquivTensor`,
`HolFol.atWord_ceFamilyEquivTensor`).

The polynomial forms on a simplex satisfy the conditions on `𝓑` for every `k`
(`HolFol.projective_form`, `HolFol.formCdga_isNonneg`, `HolFol.exists_formCdga_gr_eq_bot`). -/
noncomputable def ceFamilyEquivTensor :
    LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (t.tensor 𝓑 ht).toPreLInfAlgebroid ≃
      {H : CdgaHom (ceCdga t) (𝓑.tensor (ceCdga s)) //
        (∀ a, H.toAlgHom ((ceFunctions t).toAlgHom a) =
          tm 𝓑 (ceCdga s) 1 ((ceFunctions s).toAlgHom a)) ∧
        (CdgaHom.lTensor 𝓑 (ceAug s)).comp H = (inclA 𝓑 (Cdga.ofComm k A)).comp (ceAug t)} :=
  (ceFamilyEquiv neg fin h𝓑 h𝓑').trans
    (tensorFamilyEquiv t (ceTensor_bijective 𝓑 s hs negW finW h𝓑)).symm

/-- The composition of the homomorphism which belongs to `K` with the comparison homomorphism is the
family of pull-backs along `K`. This determines the homomorphism, because the comparison
homomorphism is injective. -/
theorem ceTensor_comp_ceFamilyEquivTensor
    (K : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (t.tensor 𝓑 ht).toPreLInfAlgebroid) :
    (ceTensor 𝓑 s hs).comp (ceFamilyEquivTensor negW finW neg fin h𝓑 h𝓑' K).1 = ceFamily K :=
  congrArg Subtype.val ((tensorFamilyEquiv t
    (ceTensor_bijective 𝓑 s hs negW finW h𝓑)).apply_symm_apply (ceFamilyEquiv neg fin h𝓑 h𝓑' K))

/-- **The values of the homomorphism which belongs to `K`.** Let `φ` be a cochain on `t`, and let
`c` be a word of `𝓦`. The homomorphism `H` which belongs to `K` sends `φ` to an element `H φ` of the
tensor product of `𝓑` and the Chevalley–Eilenberg algebra of `s`. If we evaluate the second factor
of `H φ` on `c`, then we get the value of the constant family of `φ` on the image of `c` under the
map of coalgebras of `K`. -/
theorem atWord_ceFamilyEquivTensor
    (K : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (t.tensor 𝓑 ht).toPreLInfAlgebroid) {n : ℤ}
    (φ : cochains 𝓜.toGrModule n) (c : GSym 𝓦.gr) :
    tensorMapRight 𝓑 (ceCdga s) (Cdga.ofComm k A) (atWord 𝓦.toGrModule c)
      ((ceFamilyEquivTensor negW finW neg fin h𝓑 h𝓑' K).1.toAlgHom (ofCochain n φ)) =
      (constFamily 𝓑 𝓜.toGrModule n φ : GSym (𝓜.toGrModule.tensor 𝓑).gr →ₗ[k]
        TAlg 𝓑 (Cdga.ofComm k A)) (expo K.F (incS 𝓑 𝓦.toGrModule c)) := by
  rw [← atWord_ceTensor 𝓑 s hs]
  refine (congrArg _ (CdgaHom.congr_apply
    (ceTensor_comp_ceFamilyEquivTensor negW finW neg fin h𝓑 h𝓑' K) (ofCochain n φ))).trans ?_
  rw [ceFamily_ofCochain, atWord_ofCochain]
  rfl

variable [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
  [Module.Projective A P] {𝓟 : DGModule (Cdga.ofComm k A) P} {p : LInfAlgebroid 𝓟.toGrModule}
  {hp : ∀ x, p.q (ι 𝓟.gr x) = 𝓟.d x} (negP : ∀ i, 0 ≤ i → 𝓟.gr i = ⊥)
  (finP : ∀ i, (𝓟.toGrModule.baseGr i).FG)

/-- **Compositions in the polynomial dictionary.** Let `H` and `H'` be the homomorphisms which
belong to the `L∞`-morphisms `K` from `s` to `t` and `L` from `t` to `p` with the parameters `𝓑`.
The homomorphism which belongs to the composition of `K` and `L` is the composition of `H'` with the
homomorphism `b ⊗ φ ↦ (b ⊗ 1) * H φ`. In other words, we first apply `H'`, then we apply `H` to the
second factor, and then we multiply the two factors with parameters. -/
theorem ceFamilyEquivTensor_comp
    (L : LInfHom (t.tensor 𝓑 ht).toPreLInfAlgebroid (p.tensor 𝓑 hp).toPreLInfAlgebroid)
    (K : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (t.tensor 𝓑 ht).toPreLInfAlgebroid) :
    (ceFamilyEquivTensor negW finW negP finP h𝓑 h𝓑' (L.comp K)).1 =
      ((inclB 𝓑 (ceCdga s)).tensorLift (ceFamilyEquivTensor negW finW neg fin h𝓑 h𝓑' K).1).comp
        (ceFamilyEquivTensor neg fin negP finP h𝓑 h𝓑' L).1 := by
  refine (CdgaHom.cancel_left (ceTensor_injective 𝓑 s hs)).1 ?_
  rw [ceTensor_comp_ceFamilyEquivTensor, ceFamily_comp, ← CdgaHom.comp_assoc,
    CdgaHom.comp_tensorLift, ceTensor_comp_inclB, ceTensor_comp_ceFamilyEquivTensor,
    ← ceTensor_comp_ceFamilyEquivTensor neg fin negP finP h𝓑 h𝓑' L, ← CdgaHom.comp_assoc,
    cePull_comp_ceTensor]

/-- The homomorphism which belongs to the identity is `x ↦ 1 ⊗ x`. -/
theorem ceFamilyEquivTensor_id :
    (ceFamilyEquivTensor neg fin neg fin h𝓑 h𝓑'
      (LInfHom.id (t.tensor 𝓑 ht).toPreLInfAlgebroid)).1 = inclA 𝓑 (ceCdga t) := by
  refine (CdgaHom.cancel_left (ceTensor_injective 𝓑 t ht)).1 ?_
  rw [ceTensor_comp_ceFamilyEquivTensor, ceTensor_comp_inclA, ceFamily, cePull_id]
  rfl

end Dictionary

/-! ### The mapping spaces -/

open CategoryTheory MonoidalCategory Opposite SimplicialCategory Simplicial

section ParameterMaps

variable {k A B B' W M : Type*} [CommRing k] [CommRing A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring B'] [Algebra k B'] {𝓑 : Cdga k B} {𝓑' : Cdga k B'} [AddCommGroup W] [Module k W]
  [Module A W] [AddCommGroup M] [Module k M] [Module A M] {𝓦 : GrModule (Cdga.ofComm k A) W}
  {s : LInfAlgebroid 𝓦} {𝓜 : GrModule (Cdga.ofComm k A) M} {t : LInfAlgebroid 𝓜}
  {H : CdgaHom (ceCdga t) (𝓑.tensor (ceCdga s))}

/-- The change of parameters preserves the condition `H a = 1 ⊗ a` for functions `a`. -/
theorem tensor_comp_apply_functions (φ : CdgaHom 𝓑 𝓑')
    (h : ∀ a, H.toAlgHom ((ceFunctions t).toAlgHom a) =
      tm 𝓑 (ceCdga s) 1 ((ceFunctions s).toAlgHom a)) (a : A) :
    ((φ.tensor (ceCdga s)).comp H).toAlgHom ((ceFunctions t).toAlgHom a) =
      tm 𝓑' (ceCdga s) 1 ((ceFunctions s).toAlgHom a) :=
  (congrArg (φ.tensor (ceCdga s)).toAlgHom (h a)).trans
    (CdgaHom.congr_apply (CdgaHom.tensor_comp_inclA φ) _)

/-- The change of parameters preserves the condition `(1 ⊗ ε) H = ι ε`. -/
theorem lTensor_ceAug_comp_tensor_comp (φ : CdgaHom 𝓑 𝓑')
    (h : (CdgaHom.lTensor 𝓑 (ceAug s)).comp H =
      (inclA 𝓑 (Cdga.ofComm k A)).comp (ceAug t)) :
    (CdgaHom.lTensor 𝓑' (ceAug s)).comp ((φ.tensor (ceCdga s)).comp H) =
      (inclA 𝓑' (Cdga.ofComm k A)).comp (ceAug t) := by
  rw [← CdgaHom.comp_assoc, ← CdgaHom.tensor_comp_lTensor, CdgaHom.comp_assoc, h,
    ← CdgaHom.comp_assoc, CdgaHom.tensor_comp_inclA]

end ParameterMaps

section Space

variable {k A W M : Type u} [Field k] [CommRing A] [Algebra k A] [AddCommGroup W] [Module k W]
  [Module A W] [AddCommGroup M] [Module k M] [Module A M]

/-- **The simplicial set of pointed polynomial homomorphisms.** Let `s` and `t` be `L∞`-algebroids
over a commutative algebra `A` over a field `k`. An `n`-simplex is a homomorphism `H` of dg algebras
from the Chevalley–Eilenberg algebra of `t` to the tensor product of the algebra `Ω (Δ ^ n)` of
polynomial forms on the `n`-simplex and the Chevalley–Eilenberg algebra of `s` with the following
two properties.

* `H a = 1 ⊗ a` for all functions `a` in `A`.
* `H` is pointed: `(1 ⊗ ε) H = ι ε`. Here `ε` is the augmentation, which is the value on the empty
  word, and `ι` is the inclusion `a ↦ 1 ⊗ a` of `A` into `Ω (Δ ^ n) ⊗ A`.

A morphism of the simplex category acts by the pull-back of polynomial forms in the first factor.
The tensor product is algebraic: its elements are finite sums of products of forms and cochains. -/
noncomputable def polyTensorSSet {𝓦 : GrModule (Cdga.ofComm k A) W} (s : LInfAlgebroid 𝓦)
    {𝓜 : GrModule (Cdga.ofComm k A) M} (t : LInfAlgebroid 𝓜) : SSet.{u} where
  obj a := {H : CdgaHom (ceCdga t) ((formCdga k a.unop.len).tensor (ceCdga s)) //
    (∀ x, H.toAlgHom ((ceFunctions t).toAlgHom x) =
      tm (formCdga k a.unop.len) (ceCdga s) 1 ((ceFunctions s).toAlgHom x)) ∧
    (CdgaHom.lTensor (formCdga k a.unop.len) (ceAug s)).comp H =
      (inclA (formCdga k a.unop.len) (Cdga.ofComm k A)).comp (ceAug t)}
  map f := ↾fun H ↦ ⟨((formPullback k f.unop).tensor (ceCdga s)).comp H.1,
    tensor_comp_apply_functions _ H.2.1, lTensor_ceAug_comp_tensor_comp _ H.2.2⟩
  map_id a := ConcreteCategory.hom_ext _ _ fun H ↦ Subtype.ext <|
    (congrArg (fun φ ↦ (CdgaHom.tensor φ (ceCdga s)).comp H.1) (formPullback_id k a.unop)).trans
      (by rw [CdgaHom.tensor_id]; rfl)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun H ↦ Subtype.ext <|
    (congrArg (fun φ ↦ (CdgaHom.tensor φ (ceCdga s)).comp H.1)
      (formPullback_comp k g.unop f.unop)).trans (by rw [CdgaHom.tensor_comp]; rfl)

/-- A morphism of the simplex category acts on a pointed polynomial homomorphism by the pull-back of
polynomial forms in the first factor. -/
theorem polyTensorSSet_map {𝓦 : GrModule (Cdga.ofComm k A) W} (s : LInfAlgebroid 𝓦)
    {𝓜 : GrModule (Cdga.ofComm k A) M} (t : LInfAlgebroid 𝓜) {a b : SimplexCategoryᵒᵖ}
    (f : a ⟶ b) (H : (polyTensorSSet s t).obj a) : Subtype.val ((polyTensorSSet s t).map f H) =
      ((formPullback k f.unop).tensor (ceCdga s)).comp (Subtype.val H) := rfl

variable [CharZero k] [IsScalarTower k A W] {𝓦 : DGModule (Cdga.ofComm k A) W}
  {s : LInfAlgebroid 𝓦.toGrModule} (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)
  (negW : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥) (finW : ∀ i, (𝓦.toGrModule.baseGr i).FG)

/-- **Pointed polynomial homomorphisms are pointed families of homomorphisms.** Let `k` be a field
of characteristic zero, and let `s` be an `L∞`-algebroid on a dg module `𝓦` over a commutative
algebra `A` over `k`. Let `𝓦` be zero in all degrees `i ≥ 0` and finitely generated in each degree.
Then the composition with the comparison homomorphism `HolFol.ceTensor` is an isomorphism from the
simplicial set of pointed homomorphisms with values in the tensor products of `Ω (Δ ^ n)` and the
Chevalley–Eilenberg algebra of `s` to the simplicial set of pointed families of homomorphisms with
values in the cochains on `Ω (Δ ^ n) ⊗ s`. -/
noncomputable def polyTensorSSetIso {𝓜 : GrModule (Cdga.ofComm k A) M} (t : LInfAlgebroid 𝓜) :
    polyTensorSSet s t ≅ polyFamilySSet hs t :=
  NatIso.ofComponents (fun a ↦ Equiv.toIso (tensorFamilyEquiv t
    (ceTensor_bijective_formCdga a.unop.len s hs negW finW))) fun f ↦
      ConcreteCategory.hom_ext _ _ fun H ↦ Subtype.ext <|
        congrArg (fun φ ↦ CdgaHom.comp φ (Subtype.val H))
          (ceParamMap_comp_ceTensor s hs (formPullback k f.unop)).symm

variable [IsScalarTower k A M] {𝓜 : DGModule (Cdga.ofComm k A) M}
  {t : LInfAlgebroid 𝓜.toGrModule} (ht : ∀ x, t.q (ι 𝓜.gr x) = 𝓜.d x) [Module.Projective A M]
  (neg : ∀ i, 0 ≤ i → 𝓜.gr i = ⊥) (fin : ∀ i, (𝓜.toGrModule.baseGr i).FG)

/-- **The dictionary for mapping spaces, in the form of the paper.** Let `k` be a field of
characteristic zero, and let `s` and `t` be `L∞`-algebroids on dg modules `𝓦` and `𝓜` over a
commutative algebra `A` over `k`. Let both modules be zero in all degrees `i ≥ 0` and finitely
generated in each degree, and let `𝓜` be projective. Then the mapping space from `s` to `t` is
isomorphic to the simplicial set of pointed polynomial homomorphisms from the Chevalley–Eilenberg
algebra of `t` to the tensor products of the polynomial forms on the simplices and the
Chevalley–Eilenberg algebra of `s`. On the simplices of each dimension it is the bijection
`HolFol.ceFamilyEquivTensor`. -/
noncomputable def mapSSetIsoTensor : mapSSet hs ht ≅ polyTensorSSet s t :=
  mapSSetIso hs ht neg fin ≪≫ (polyTensorSSetIso hs negW finW t).symm

section

variable (a : SimplexCategoryᵒᵖ)
  (K : LInfHom (s.tensor (formCdga k a.unop.len) hs).toPreLInfAlgebroid
    (t.tensor (formCdga k a.unop.len) ht).toPreLInfAlgebroid)

/-- On the simplices of each dimension the isomorphism of `mapSSetIsoTensor` is the bijection
`ceFamilyEquivTensor`. -/
theorem mapSSetIsoTensor_hom_app : (mapSSetIsoTensor hs negW finW ht neg fin).hom.app a K =
    ceFamilyEquivTensor negW finW neg fin (formCdga_isNonneg k a.unop.len)
      (exists_formCdga_gr_eq_bot k a.unop.len) K := rfl

/-- The composition of the pointed homomorphism which belongs to a simplex `K` of the mapping space
with the comparison homomorphism is the family of pull-backs along `K`. -/
theorem ceTensor_comp_mapSSetIsoTensor : (ceTensor (formCdga k a.unop.len) s hs).comp
    (Subtype.val ((mapSSetIsoTensor hs negW finW ht neg fin).hom.app a K)) = ceFamily K :=
  ceTensor_comp_ceFamilyEquivTensor negW finW neg fin (formCdga_isNonneg k a.unop.len)
    (exists_formCdga_gr_eq_bot k a.unop.len) K

end

end Space

namespace LInfAlgebroidCat

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
  {X Y Z : LInfAlgebroidCat (Cdga.ofComm k A)}

section

variable [Module.Projective A Y.carrier] (hX : X.IsConnective) (hX' : X.IsDegreewiseFinite)
  (hY : Y.IsConnective) (hY' : Y.IsDegreewiseFinite)

/-- **The mapping spaces in terms of pointed polynomial homomorphisms.** Let `X` and `Y` be
`L∞`-algebroids over a commutative algebra `A` over a field of characteristic zero, in negative
degrees and finitely generated in each degree, and let `Y` be projective. Then the mapping space
from `X` to `Y` is isomorphic to the simplicial set of pointed polynomial homomorphisms from the
Chevalley–Eilenberg algebra of `Y` to the tensor products of the polynomial forms on the simplices
and the Chevalley–Eilenberg algebra of `X`. The isomorphism is compatible with the identities and
the compositions of the simplicial category (`HolFol.LInfAlgebroidCat.mapSSetIsoTensor_eId`,
`HolFol.LInfAlgebroidCat.mapSSetIsoTensor_sHomComp`). -/
noncomputable def mapSSetIsoTensor : mapSSet X.str_ι Y.str_ι ≅ polyTensorSSet X.str Y.str :=
  HolFol.mapSSetIsoTensor X.str_ι hX hX' Y.str_ι hY hY'

/-- The composition of the pointed homomorphism which belongs to a simplex `K` of the mapping space
with the comparison homomorphism is the family of pull-backs along `K`. -/
theorem ceTensor_comp_mapSSetIsoTensor (a : SimplexCategoryᵒᵖ)
    (K : LInfHom (X.str.tensor (formCdga k a.unop.len) X.str_ι).toPreLInfAlgebroid
      (Y.str.tensor (formCdga k a.unop.len) Y.str_ι).toPreLInfAlgebroid) :
    (ceTensor (formCdga k a.unop.len) X.str X.str_ι).comp
      (Subtype.val ((mapSSetIsoTensor hX hX' hY hY').hom.app a K)) = ceFamily K :=
  HolFol.ceTensor_comp_mapSSetIsoTensor X.str_ι hX hX' Y.str_ι hY hY' a K

section

variable {n : ℕ}

/-- **The identities of the simplicial category in terms of pointed polynomial homomorphisms.** Let
`Y` be an `L∞`-algebroid over a commutative algebra `A` over a field of characteristic zero, in
negative degrees, projective and finitely generated in each degree. The homomorphism which belongs
to the `n`-simplex of the identity of `Y` is `x ↦ 1 ⊗ x`. -/
theorem mapSSetIsoTensor_eId (x : (𝟙_ SSet.{u}) _⦋n⦌) :
    Subtype.val ((mapSSetIsoTensor hY hY' hY hY').hom.app (op ⦋n⦌)
      ((eId SSet.{u} Y).app (op ⦋n⦌) x)) = inclA (formCdga k n) (ceCdga Y.str) :=
  ceFamilyEquivTensor_id (ht := Y.str_ι) hY hY' (formCdga_isNonneg k n)
    (exists_formCdga_gr_eq_bot k n)

/-- **The compositions of the simplicial category in terms of pointed polynomial homomorphisms.**
Let `X`, `Y` and `Z` be `L∞`-algebroids over a commutative algebra `A` over a field of
characteristic zero, in negative degrees and finitely generated in each degree, and let `Y` and `Z`
be projective. Let `H` and `H'` be the homomorphisms which belong to an `n`-simplex `K` of the
mapping space from `X` to `Y` and to an `n`-simplex `L` of the mapping space from `Y` to `Z`. The
homomorphism which belongs to the composition of `K` and `L` is the composition of `H'` with the
homomorphism `b ⊗ x ↦ (b ⊗ 1) * H x`. -/
theorem mapSSetIsoTensor_sHomComp [Module.Projective A Z.carrier] (hZ : Z.IsConnective)
    (hZ' : Z.IsDegreewiseFinite) (K : (sHom X Y) _⦋n⦌) (L : (sHom Y Z) _⦋n⦌) :
    Subtype.val ((mapSSetIsoTensor hX hX' hZ hZ').hom.app (op ⦋n⦌)
      ((sHomComp X Y Z).app (op ⦋n⦌) (K, L))) =
    ((inclB (formCdga k n) (ceCdga X.str)).tensorLift
      (Subtype.val ((mapSSetIsoTensor hX hX' hY hY').hom.app (op ⦋n⦌) K))).comp
        (Subtype.val ((mapSSetIsoTensor hY hY' hZ hZ').hom.app (op ⦋n⦌) L)) :=
  ceFamilyEquivTensor_comp (hs := X.str_ι) (ht := Y.str_ι) (hp := Z.str_ι) hX hX' hY hY'
    (formCdga_isNonneg k n) (exists_formCdga_gr_eq_bot k n) hZ hZ' L K

end

/-- **The reduced polynomial dictionary, in the form of the paper.** Let `X` and `Y` be
`L∞`-algebroids over a commutative algebra `A` over a field of characteristic zero, in negative
degrees and finitely generated in each degree, and let `Y` be projective. Then the simplicial set of
the `L∞`-morphisms over `A` from `X` to the connective covers of the extensions of `Y` with constant
anchor to the polynomial forms on the simplices is isomorphic to the simplicial set of pointed
polynomial homomorphisms. So the `n`-simplices of the mapping space are the homomorphisms `H` of dg
algebras from the Chevalley–Eilenberg algebra of `Y` to the tensor product of `Ω (Δ ^ n)` and the
Chevalley–Eilenberg algebra of `X` with `H a = 1 ⊗ a` for all functions `a` and `(1 ⊗ ε) H = ι ε`.
The values of `H` are given by `HolFol.LInfAlgebroidCat.atWord_mapPolyIsoTensor`.

The hypothesis `h` that `Y` has no higher anchors is automatic, because `Y` lies in negative degrees
(`HolFol.LInfAlgebroidCat.IsConnective.strictAnchor`). It is an argument because the definition of
`mapPoly` uses it. -/
noncomputable def mapPolyIsoTensor (h : Y.str.StrictAnchor) :
    mapPoly X Y h ≅ polyTensorSSet X.str Y.str :=
  mapPolyIso hX hY hY' h ≪≫ (polyTensorSSetIso X.str_ι hX hX' Y.str).symm

variable (h : Y.str.StrictAnchor) (a : SimplexCategoryᵒᵖ)
  (F : X ⟶ (Y.cotensor h (formCdga k a.unop.len)).connectiveCover)

/-- The composition of the pointed homomorphism which belongs to a morphism `F` with the comparison
homomorphism is the pointed family of homomorphisms which belongs to `F`. -/
theorem ceTensor_comp_mapPolyIsoTensor : (ceTensor (formCdga k a.unop.len) X.str X.str_ι).comp
    (Subtype.val ((mapPolyIsoTensor hX hX' hY hY' h).hom.app a F)) =
      Subtype.val ((mapPolyIso hX hY hY' h).hom.app a F) :=
  congrArg Subtype.val ((tensorFamilyEquiv Y.str (ceTensor_bijective_formCdga a.unop.len X.str
    X.str_ι hX hX')).apply_symm_apply ((mapPolyIso hX hY hY' h).hom.app a F))

/-- **The values of the pointed homomorphism which belongs to a morphism.** Let `F` be a morphism
from `X` to the connective cover of `Y ⊠ Ω (Δ ^ n)`, and let `H` be the pointed polynomial
homomorphism which belongs to `F`. Let `φ` be a cochain on `Y`, and let `c` be a word of `X`. If we
evaluate the second factor of `H φ` on `c`, then we get the value of the constant family of `φ` on
the image of `c` under the map of coalgebras of `F`. -/
theorem atWord_mapPolyIsoTensor {m : ℤ} (φ : cochains Y.dg.toGrModule m) (c : GSym X.dg.gr) :
    tensorMapRight (formCdga k a.unop.len) (ceCdga X.str) (Cdga.ofComm k A)
      (atWord X.dg.toGrModule c)
      ((Subtype.val ((mapPolyIsoTensor hX hX' hY hY' h).hom.app a F)).toAlgHom (ofCochain m φ)) =
    (constFamily (formCdga k a.unop.len) Y.dg.toGrModule m φ :
      GSym (Y.dg.toGrModule.tensor (formCdga k a.unop.len)).gr →ₗ[k]
        TAlg (formCdga k a.unop.len) (Cdga.ofComm k A))
      (expo (Y.cotensorIncl h _ ∘ₗ LInfHom.F (F ≫ connectiveCoverι _)) c) := by
  rw [← atWord_ceTensor _ X.str X.str_ι]
  refine (congrArg _ (CdgaHom.congr_apply
    (ceTensor_comp_mapPolyIsoTensor hX hX' hY hY' h a F) (ofCochain m φ))).trans ?_
  rw [← CdgaHom.ofCochain_onCochains, atWord_ofCochain]
  exact onCochains_mapPolyIso hX hY hY' h a F m c φ

end

/-! ### Edges of the mapping space -/

/-- **Pointed polynomial cylinders.** Let `F` and `G` be `L∞`-morphisms from `X` to `Y`, and let `Ω`
be the algebra of polynomial forms on the interval. A pointed polynomial cylinder from `F` to `G` is
a homomorphism `H` of dg algebras from the Chevalley–Eilenberg algebra of `Y` to the tensor product
of `Ω` and the Chevalley–Eilenberg algebra of `X` with the following properties.

* `H` is the identity on functions: `H a = 1 ⊗ a` for all `a` in `A`.
* `H` is pointed: `(1 ⊗ ε) H = ι ε`. Here `ε` is the augmentation, which is the value on the empty
  word, and `ι` is the inclusion `a ↦ 1 ⊗ a` of `A` into `Ω ⊗ A`.
* The values of `H` at the end points `0` and `1` of the interval are the pull-backs of cochains
  along `F` and along `G`.

The relation `JoinedByCylinder F G` says that there is such a cylinder. -/
def JoinedByCylinder (F G : X ⟶ Y) : Prop :=
  ∃ H : CdgaHom (ceCdga Y.str) ((formCdga k 1).tensor (ceCdga X.str)),
    (∀ a, H.toAlgHom ((ceFunctions Y.str).toAlgHom a) =
      tm (formCdga k 1) (ceCdga X.str) 1 ((ceFunctions X.str).toAlgHom a)) ∧
    (CdgaHom.lTensor (formCdga k 1) (ceAug X.str)).comp H =
      (inclA (formCdga k 1) (Cdga.ofComm k A)).comp (ceAug Y.str) ∧
    (evalHom (formVertex k 1 0) (ceCdga X.str)).comp H = cePull F ∧
    (evalHom (formVertex k 1 1) (ceCdga X.str)).comp H = cePull G

/-- **Pointed polynomial cylinders and families of homomorphisms.** Let `X` and `Y` be
`L∞`-algebroids over a commutative algebra `A` over a field of characteristic zero. Let `X` lie in
negative degrees and be finitely generated in each degree, and let `F` and `G` be morphisms from `X`
to `Y`. There is a pointed polynomial cylinder from `F` to `G` if and only if there is a pointed
family of homomorphisms over the interval, from the Chevalley–Eilenberg algebra of `Y` to the
Chevalley–Eilenberg algebra of `X`, which is the identity on functions and has the values `cePull F`
and `cePull G` at the end points `0` and `1` of the interval. -/
theorem joinedByCylinder_iff_exists_family (hX : X.IsConnective) (hX' : X.IsDegreewiseFinite)
    {F G : X ⟶ Y} : JoinedByCylinder F G ↔
      ∃ H : CdgaHom (ceCdga Y.str) (ceCdga (X.str.tensor (formCdga k 1) X.str_ι)),
        H.IsOver (ceFunctions Y.str) (ceFamilyFunctions (X.str.tensor (formCdga k 1) X.str_ι)) ∧
        IsPointedFamily H ∧ (ceEval X.str X.str_ι (formVertex k 1 0)).comp H = cePull F ∧
        (ceEval X.str X.str_ι (formVertex k 1 1)).comp H = cePull G := by
  have h := ceTensor_bijective_formCdga 1 X.str X.str_ι hX hX'
  refine ⟨fun ⟨H, h₁, h₂, h₃, h₄⟩ ↦ ⟨(ceTensor (formCdga k 1) X.str X.str_ι).comp H,
    isOver_ceTensor_comp h₁, isPointedFamily_ceTensor_comp_iff.2 h₂, ?_, ?_⟩,
    fun ⟨H, h₁, h₂, h₃, h₄⟩ ↦ ?_⟩
  · rw [← CdgaHom.comp_assoc, ceEval_comp_ceTensor, h₃]
  · rw [← CdgaHom.comp_assoc, ceEval_comp_ceTensor, h₄]
  · obtain ⟨⟨H, h₅, h₆⟩, h₇⟩ := (tensorFamilyEquiv Y.str h).surjective ⟨H, h₁, h₂⟩
    obtain rfl : (ceTensor (formCdga k 1) X.str X.str_ι).comp H = _ := congrArg Subtype.val h₇
    refine ⟨H, h₅, h₆, ?_, ?_⟩
    · rw [← h₃, ← CdgaHom.comp_assoc, ceEval_comp_ceTensor]
    · rw [← h₄, ← CdgaHom.comp_assoc, ceEval_comp_ceTensor]

/-- **The edges of the mapping space are the pointed polynomial cylinders.** Let `X` and `Y` be
`L∞`-algebroids over a commutative algebra `A` over a field of characteristic zero, in negative
degrees and finitely generated in each degree, and let `Y` be projective. Let `F` and `G` be
morphisms from `X` to `Y`. There is an edge from `F` to `G` in the mapping space from `X` to `Y` if
and only if there is a pointed polynomial cylinder from `F` to `G`. -/
theorem nonempty_edge_iff_joinedByCylinder [Module.Projective A Y.carrier] (hX : X.IsConnective)
    (hX' : X.IsDegreewiseFinite) (hY : Y.IsConnective) (hY' : Y.IsDegreewiseFinite)
    {F G : X ⟶ Y} :
    Nonempty (SSet.Edge (homEquiv' X Y F) (homEquiv' X Y G)) ↔ JoinedByCylinder F G :=
  (nonempty_edge_iff_exists_family hY hY').trans (joinedByCylinder_iff_exists_family hX hX').symm

end LInfAlgebroidCat

end HolFol
