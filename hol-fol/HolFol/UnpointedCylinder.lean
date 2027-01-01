module

public import HolFol.CentralExtension
public import HolFol.CochainTensor
public import HolFol.Contraction
public import HolFol.DiscreteMapping

/-!
# An unpointed cylinder which identifies different morphisms

Two morphisms `F` and `G` of `L∞`-algebroids are joined by a polynomial cylinder
(`HolFol.LInfAlgebroidCat.JoinedByCylinder`) if there is a homomorphism `H` of dg algebras from the
Chevalley–Eilenberg algebra of the target to the tensor product of the polynomial forms on the
interval and the Chevalley–Eilenberg algebra of the source, such that `H` is the identity on
functions, is compatible with the augmentations, and has the pull-backs of cochains along `F` and
`G` as its values at the end points of the interval. The compatibility with the augmentations is
called pointedness. We show by an example that this condition cannot be omitted, even if the complex
is a free module of finite rank in one degree.

**The example.** Let `A` be a commutative algebra over a field `k` of characteristic zero with a
derivation `D` and an element `x` with `D x = 1`. Let `L` be the free module `A × A` with the
bracket `[(f, u), (g, v)] = (f D g - g D f, f D v - g D u)` and the anchor `(f, u) ↦ f D`
(`HolFol.LInfAlgebroidCat.centralExtension`). For the smooth functions on the real line this is the
Lie algebroid `T ℝ ⊕ ℝ z`. For a function `c` the map `F_c (f, u) = (f, u + c f)` is an automorphism
of `L` (`HolFol.LInfAlgebroidCat.shear`). Let `ε` and `η` be the two coordinates of the
Chevalley–Eilenberg algebra. The pull-back along `F_c` is the identity on functions and on `ε`, and
it sends `η` to `η + c ε`. The formulas

`H a = 1 ⊗ a`, `H ε = 1 ⊗ ε`, `H η = 1 ⊗ η + t ⊗ ε + dt ⊗ x`

define a homomorphism of dg algebras with the values `F_0 ^ *` and `F_1 ^ *` at the end points,
because `t ⊗ ε + dt ⊗ x` is the differential of `t ⊗ x`. But `H` is not pointed, and `F_0` and `F_1`
are not homotopic.

* `HolFol.LInfAlgebroidCat.unpointedCylinder`: the homomorphism `H`, for every constant `c` in place
  of `1`. It is the twist (`HolFol.CdgaHom.twist`) of `φ ↦ 1 ⊗ φ` by the contraction
  (`HolFol.CEAlg.contract`) with the central element `z = (0, 1)` and by the closed element
  `c (t ⊗ ε + dt ⊗ x)`.
* `HolFol.LInfAlgebroidCat.evalHom_zero_comp_unpointedCylinder`,
  `HolFol.LInfAlgebroidCat.evalHom_one_comp_unpointedCylinder`: its values at the end points.
* `HolFol.LInfAlgebroidCat.lTensor_ceAug_unpointedCylinder_ceEta`,
  `HolFol.LInfAlgebroidCat.unpointedCylinder_not_pointed`: the augmented value on `η` is `dt ⊗ x`,
  so `H` is not pointed.
* `HolFol.LInfAlgebroidCat.bijective_extendedCylinder`: the extension of `H` to a homomorphism which
  is linear over the polynomial forms is bijective.
* `HolFol.LInfAlgebroidCat.homotopic_shear_iff`,
  `HolFol.LInfAlgebroidCat.joinedByCylinder_shear_iff`: `F_c` and `F_c'` are homotopic, or joined by
  a pointed polynomial cylinder, only if `c = c'`. The reason is that the mapping spaces between
  `L∞`-algebroids in degree `-1` are discrete (`HolFol/DiscreteMapping.lean`).
* `HolFol.LInfAlgebroidCat.localization_map_shear_iff`: the images of `F_c` and `F_c'` in the
  localization of the category of the connective `L∞`-algebroids at the weak equivalences are equal
  only if `c = c'`. The differential of `L` is zero, so `L` is its own homology, and for `c ≠ c'`
  the automorphisms `F_c` and `F_c'` induce different maps on the homology.
* `HolFol.LInfAlgebroidCat.homotopic_iff_eqvGen_joinedByCylinder`: two morphisms of connective
  `L∞`-algebroids with finitely generated projective parts are homotopic if and only if they are
  joined by a finite chain of pointed polynomial cylinders.
* `HolFol.LInfAlgebroidCat.exists_unpointedCylinder`: **the example in one theorem.**

In the paper on global `L∞`-algebroid resolutions the polynomial forms are the right factor of the
tensor product, and the value of the cylinder on `η` is written as `η + t ε + x dt`.
-/

@[expose] public section

universe v w u

namespace HolFol

open CategoryTheory DirectSum GSym TensorProduct CEAlg

private theorem CdgaHom.comp_toAlgHom_apply {k A B C : Type*} [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] [Ring C] [Algebra k C] {𝓐 : Cdga k A} {𝓑 : Cdga k B} {𝓒 : Cdga k C}
    (ψ : CdgaHom 𝓑 𝓒) (φ : CdgaHom 𝓐 𝓑) (a : A) :
    (ψ.comp φ).toAlgHom a = ψ.toAlgHom (φ.toAlgHom a) := rfl

namespace LInfAlgebroidCat

section Cylinder

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A] (D : Derivation k A A)

/-! ### The contraction with the central element -/

/-- The contraction of the cochains on the central extension with the central element
`z = (0, 1)`. -/
noncomputable def contractCenter :
    CEAlg (centralExtension D).dg.toGrModule →ₗ[k] CEAlg (centralExtension D).dg.toGrModule :=
  contract (center_mem D)

omit [CharZero k] in
/-- The contraction of a function with the central element is zero. -/
theorem contractCenter_ceFunctions (a : A) :
    contractCenter D ((ceFunctions (centralExtension D).str).toAlgHom a) = 0 := by
  rw [ceFunctions_apply, contractCenter, contract_ofCochain]
  refine (congrArg _ (Subtype.ext (LinearMap.ext fun w ↦ ?_))).trans (map_zero _)
  change counit _ (ι _ _ * w) • a = 0
  rw [counit_ι_mul, zero_smul]

omit [CharZero k] in
/-- The contraction of `ε` with the central element is zero. -/
theorem contractCenter_ceEpsilon : contractCenter D (ceEpsilon D) = 0 := by
  rw [ceEpsilon, contractCenter, contract_ofCochain]
  refine (congrArg _ (Subtype.ext (LinearMap.ext fun w ↦ ?_))).trans (map_zero _)
  have h := congrArg (LinearMap.fst A A A)
    (letter_ι_mul (𝒲 := (centralExtension D).dg.gr) (center D) w)
  exact h.trans (smul_zero (counit (centralExtension D).dg.gr w))

omit [CharZero k] in
/-- The contraction of `η` with the central element is one. -/
theorem contractCenter_ceEta : contractCenter D (ceEta D) = 1 := by
  rw [ceEta, contractCenter, contract_ofCochain, CEAlg.one_def]
  refine ofCochain_congr (add_neg_cancel 1) (LinearMap.ext fun w ↦ ?_)
  exact congrArg (LinearMap.snd A A A)
    (letter_ι_mul (𝒲 := (centralExtension D).dg.gr) (center D) w)

omit [CharZero k] in
/-- The contraction with the central element commutes with the differential. -/
theorem contractCenter_d (y : CEAlg (centralExtension D).dg.toGrModule) :
    contractCenter D ((ceCdga (centralExtension D).str).d y) =
      (ceCdga (centralExtension D).str).d (contractCenter D y) :=
  contract_d _ (center_mem D) (centralExtension_q_ι_center_mul D)
    (centralExtension_Q_ι_center_mul D) y

/-! ### The change of `η` by a closed element -/

/-- **The change of `η` by a closed element.** Let `ψ` be a homomorphism of dg algebras from the
Chevalley–Eilenberg algebra of the central extension to a commutative dg algebra `𝓒`, and let `α` be
a closed element of degree one of `𝓒`. This is the homomorphism of dg algebras which agrees with `ψ`
on functions and on `ε`, and which sends `η` to `ψ η + α`. In terms of the contraction `θ` with the
central element it is `φ ↦ ψ φ + ψ (θ φ) * α`. -/
noncomputable def shiftEta {C : Type*} [Ring C] [Algebra k C] {𝓒 : Cdga k C}
    (ψ : CdgaHom (ceCdga (centralExtension D).str) 𝓒) {α : C} (hα : α ∈ 𝓒.gr 1)
    (hdα : 𝓒.d α = 0) : CdgaHom (ceCdga (centralExtension D).str) 𝓒 :=
  ψ.twist (ψ.toAlgHom.toLinearMap ∘ₗ contractCenter D)
    (fun i y hy ↦ ψ.map_mem (isHomog_contract (center_mem D) i y hy))
    (fun a m b hb ↦ by
      change ψ.toAlgHom (contractCenter D (a * b)) = _
      rw [contractCenter, contract_mul (center_mem D) a hb, map_add, mul_neg_one,
        Int.negOnePow_neg]
      exact congrArg₂ (· + ·) (map_mul ψ.toAlgHom _ _)
        ((map_units_smul ψ.toAlgHom.toLinearMap _ _).trans
          (congrArg _ (map_mul ψ.toAlgHom _ _))))
    (fun a ↦ by
      change ψ.toAlgHom (contractCenter D _) = 𝓒.d (ψ.toAlgHom (contractCenter D a))
      rw [contractCenter_d, ψ.map_d])
    hα hdα (𝓒.mul_self_eq_zero hα)

section ShiftEta

variable {C : Type*} [Ring C] [Algebra k C] {𝓒 : Cdga k C}
  (ψ : CdgaHom (ceCdga (centralExtension D).str) 𝓒) {α : C} (hα : α ∈ 𝓒.gr 1) (hdα : 𝓒.d α = 0)

theorem shiftEta_apply (y : CEAlg (centralExtension D).dg.toGrModule) :
    (shiftEta D ψ hα hdα).toAlgHom y =
      ψ.toAlgHom y + ψ.toAlgHom (contractCenter D y) * α := rfl

theorem shiftEta_ceFunctions (a : A) :
    (shiftEta D ψ hα hdα).toAlgHom ((ceFunctions (centralExtension D).str).toAlgHom a) =
      ψ.toAlgHom ((ceFunctions (centralExtension D).str).toAlgHom a) := by
  rw [shiftEta_apply, contractCenter_ceFunctions, map_zero, zero_mul, add_zero]

theorem shiftEta_ceEpsilon :
    (shiftEta D ψ hα hdα).toAlgHom (ceEpsilon D) = ψ.toAlgHom (ceEpsilon D) := by
  rw [shiftEta_apply, contractCenter_ceEpsilon, map_zero, zero_mul, add_zero]

theorem shiftEta_ceEta :
    (shiftEta D ψ hα hdα).toAlgHom (ceEta D) = ψ.toAlgHom (ceEta D) + α := by
  rw [shiftEta_apply, contractCenter_ceEta, map_one ψ.toAlgHom, one_mul]

end ShiftEta

/-! ### The cylinder -/

/-- The element `t ⊗ ε + dt ⊗ x` of degree one of the tensor product of the polynomial forms on the
interval and the Chevalley–Eilenberg algebra of the central extension. Here `t` is the coordinate
which is zero at the vertex `0` and one at the vertex `1`. -/
noncomputable def cylinderForm (x : A) :
    TAlg (formCdga k 1) (ceCdga (centralExtension D).str) :=
  tm (formCdga k 1) (ceCdga (centralExtension D).str) (coordForm k 1 1) (ceEpsilon D) +
    tm (formCdga k 1) (ceCdga (centralExtension D).str) ((formCdga k 1).d (coordForm k 1 1))
      ((ceFunctions (centralExtension D).str).toAlgHom x)

omit [CharZero k] in
/-- If `D x = 1`, then `t ⊗ ε + dt ⊗ x` is the differential of `t ⊗ x`. -/
theorem d_coordForm_tm {x : A} (hx : D x = 1) :
    ((formCdga k 1).tensor (ceCdga (centralExtension D).str)).d
      (tm (formCdga k 1) (ceCdga (centralExtension D).str) (coordForm k 1 1)
        ((ceFunctions (centralExtension D).str).toAlgHom x)) = cylinderForm D x := by
  rw [tensor_d_tm (coordForm_mem k 1 1), ceCdga_d_ceFunctions, hx, map_one, one_mul,
    Int.negOnePow_zero, one_smul, add_comm]
  rfl

omit [CharZero k] in
theorem cylinderForm_mem (x : A) :
    cylinderForm D x ∈ ((formCdga k 1).tensor (ceCdga (centralExtension D).str)).gr 1 :=
  Submodule.add_mem (((formCdga k 1).tensor (ceCdga (centralExtension D).str)).gr 1)
    (tm_mem_tensorGr _ _ (zero_add 1) (coordForm_mem k 1 1)
      (ofCochain_mem_ceCdga_gr (centralExtension D).str _))
    (tm_mem_tensorGr _ _ (add_zero 1) ((formCdga k 1).d_mem (coordForm_mem k 1 1))
      ((ceFunctions (centralExtension D).str).map_mem x))

/-- **The cylinder of the example.** Let `x` be a function with `D x = 1`, and let `c` be an element
of `k`. This is the homomorphism of dg algebras over `A` from the Chevalley–Eilenberg algebra of the
central extension to its tensor product with the polynomial forms on the interval which is given by
`H a = 1 ⊗ a` for all functions `a`, by `H ε = 1 ⊗ ε` and by `H η = 1 ⊗ η + c (t ⊗ ε + dt ⊗ x)`. For
`c = 1` this is the cylinder of the paper, which is written there as `H η = η + t ε + x dt`. -/
noncomputable def unpointedCylinder {x : A} (hx : D x = 1) (c : k) :
    CdgaHom (ceCdga (centralExtension D).str)
      ((formCdga k 1).tensor (ceCdga (centralExtension D).str)) :=
  shiftEta D (inclA (formCdga k 1) (ceCdga (centralExtension D).str)) (α := c • cylinderForm D x)
    (Submodule.smul_mem _ c (cylinderForm_mem D x)) (by
      rw [map_smul, ← d_coordForm_tm D hx, Cdga.d_d, smul_zero])

section Values

variable {x : A} (hx : D x = 1) (c : k)

theorem unpointedCylinder_ceFunctions (a : A) : (unpointedCylinder D hx c).toAlgHom
    ((ceFunctions (centralExtension D).str).toAlgHom a) =
      tm (formCdga k 1) (ceCdga (centralExtension D).str) 1
        ((ceFunctions (centralExtension D).str).toAlgHom a) := shiftEta_ceFunctions D _ _ _ a

theorem unpointedCylinder_ceEpsilon : (unpointedCylinder D hx c).toAlgHom (ceEpsilon D) =
    tm (formCdga k 1) (ceCdga (centralExtension D).str) 1 (ceEpsilon D) :=
  shiftEta_ceEpsilon D _ _ _

theorem unpointedCylinder_ceEta : (unpointedCylinder D hx c).toAlgHom (ceEta D) =
    tm (formCdga k 1) (ceCdga (centralExtension D).str) 1 (ceEta D) + c • cylinderForm D x :=
  shiftEta_ceEta D _ _ _

omit [CharZero k] in
/-- The value of the form `t ⊗ ε + dt ⊗ x` at the vertex `i` of the interval. -/
theorem evalHom_cylinderForm (i : Fin 2) :
    (evalHom (formVertex k 1 i) (ceCdga (centralExtension D).str)).toAlgHom (cylinderForm D x) =
      (if i = 1 then (1 : k) else 0) • ceEpsilon D := by
  rw [cylinderForm, map_add, evalHom_tm, evalHom_tm, formVertex_coordForm, (formVertex k 1 i).map_d]
  exact (congrArg (_ + ·) (zero_smul k _)).trans (add_zero _)

/-- The value of the cylinder at the vertex `0` is the pull-back of cochains along the automorphism
of the function `0`, which is the identity. -/
theorem evalHom_zero_comp_unpointedCylinder :
    (evalHom (formVertex k 1 0) (ceCdga (centralExtension D).str)).comp
      (unpointedCylinder D hx c) = cePull (shear D 0).hom := by
  refine centralExtension_hom_ext D (fun a ↦ ?_) ?_ ?_
  · rw [CdgaHom.comp_toAlgHom_apply, unpointedCylinder_ceFunctions, evalHom_tm_one,
      cePull_shear_ceFunctions]
  · rw [CdgaHom.comp_toAlgHom_apply, unpointedCylinder_ceEpsilon, evalHom_tm_one,
      cePull_shear_ceEpsilon]
  · rw [CdgaHom.comp_toAlgHom_apply, unpointedCylinder_ceEta, map_add, map_smul, evalHom_tm_one,
      evalHom_cylinderForm, cePull_shear_ceEta, map_zero, zero_mul, ite_eq_right zero_ne_one,
      zero_smul, smul_zero]

/-- The value of the cylinder at the vertex `1` is the pull-back of cochains along the automorphism
of the constant function `c`. -/
theorem evalHom_one_comp_unpointedCylinder :
    (evalHom (formVertex k 1 1) (ceCdga (centralExtension D).str)).comp
      (unpointedCylinder D hx c) = cePull (shear D (algebraMap k A c)).hom := by
  refine centralExtension_hom_ext D (fun a ↦ ?_) ?_ ?_
  · rw [CdgaHom.comp_toAlgHom_apply, unpointedCylinder_ceFunctions, evalHom_tm_one,
      cePull_shear_ceFunctions]
  · rw [CdgaHom.comp_toAlgHom_apply, unpointedCylinder_ceEpsilon, evalHom_tm_one,
      cePull_shear_ceEpsilon]
  · rw [CdgaHom.comp_toAlgHom_apply, unpointedCylinder_ceEta, map_add, map_smul, evalHom_tm_one,
      evalHom_cylinderForm, cePull_shear_ceEta, ite_eq_left rfl, one_smul, AlgHom.commutes,
      ← Algebra.smul_def]

/-- **The augmented value of the cylinder.** The homomorphism of the tensor products which is the
identity on the polynomial forms and the augmentation on the Chevalley–Eilenberg algebra sends the
value of the cylinder on the coordinate `η` to `c (dt ⊗ x)`. For a pointed cylinder this element
would be zero. -/
theorem lTensor_ceAug_unpointedCylinder_ceEta :
    (CdgaHom.lTensor (formCdga k 1) (ceAug (centralExtension D).str)).toAlgHom
      ((unpointedCylinder D hx c).toAlgHom (ceEta D)) =
        c • tm (formCdga k 1) (Cdga.ofComm k A) ((formCdga k 1).d (coordForm k 1 1)) x := by
  have h₁ : (ceAug (centralExtension D).str).toAlgHom (ceEpsilon D) = 0 :=
    (ceAug_ofCochain _ _).trans (linearCochain_apply_one _ _)
  have h₂ : (ceAug (centralExtension D).str).toAlgHom (ceEta D) = 0 :=
    (ceAug_ofCochain _ _).trans (linearCochain_apply_one _ _)
  have h₃ : (ceAug (centralExtension D).str).toAlgHom
      ((ceFunctions (centralExtension D).str).toAlgHom x) = x := ceAug_toCE _ _ x
  rw [unpointedCylinder_ceEta, map_add, map_smul, cylinderForm, map_add, CdgaHom.lTensor_tm,
    CdgaHom.lTensor_tm, CdgaHom.lTensor_tm, h₁, h₂, h₃, map_zero, map_zero, zero_add, zero_add]

/-! ### The extension of the cylinder to the polynomial forms -/

/-- The extension of the cylinder to a homomorphism which is linear over the polynomial forms on the
interval. It sends `b ⊗ φ` to the product of `b ⊗ 1` and `H φ`. -/
noncomputable def extendedCylinder : CdgaHom
    ((formCdga k 1).tensor (ceCdga (centralExtension D).str))
    ((formCdga k 1).tensor (ceCdga (centralExtension D).str)) :=
  (inclB (formCdga k 1) (ceCdga (centralExtension D).str)).tensorLift (unpointedCylinder D hx c)

theorem extendedCylinder_tm (b : Form k 1) (y : CEAlg (centralExtension D).dg.toGrModule) :
    (extendedCylinder D hx c).toAlgHom (tm (formCdga k 1) (ceCdga (centralExtension D).str) b y) =
      tm (formCdga k 1) (ceCdga (centralExtension D).str) b 1 *
        (unpointedCylinder D hx c).toAlgHom y := rfl

theorem extendedCylinder_one_tm (y : CEAlg (centralExtension D).dg.toGrModule) :
    (extendedCylinder D hx c).toAlgHom (tm (formCdga k 1) (ceCdga (centralExtension D).str) 1 y) =
      (unpointedCylinder D hx c).toAlgHom y := by
  rw [extendedCylinder_tm, tm_one_one, one_mul]

/-- The extended cylinder fixes the form `t ⊗ ε + dt ⊗ x`. -/
theorem extendedCylinder_cylinderForm :
    (extendedCylinder D hx c).toAlgHom (cylinderForm D x) = cylinderForm D x := by
  rw [cylinderForm, map_add, extendedCylinder_tm, extendedCylinder_tm, unpointedCylinder_ceEpsilon,
    unpointedCylinder_ceFunctions, ParamExt.tm_one_mul_one_tm, ParamExt.tm_one_mul_one_tm]

/-- For `c = 0` the extended cylinder is the identity. -/
theorem extendedCylinder_zero : extendedCylinder D hx 0 = CdgaHom.id _ := by
  refine CdgaHom.tensor_hom_ext (CdgaHom.tensorLift_comp_inclB _ _) ?_
  refine (CdgaHom.tensorLift_comp_inclA _ _).trans ?_
  refine centralExtension_hom_ext D (unpointedCylinder_ceFunctions D hx 0)
    (unpointedCylinder_ceEpsilon D hx 0) ?_
  rw [unpointedCylinder_ceEta, zero_smul, add_zero]
  rfl

/-- The composition of the extended cylinders for `c` and `c'` is the extended cylinder for
`c + c'`. -/
theorem extendedCylinder_comp (c' : k) :
    (extendedCylinder D hx c).comp (extendedCylinder D hx c') = extendedCylinder D hx (c + c') := by
  refine CdgaHom.tensor_hom_ext ?_ ?_
  · rw [CdgaHom.comp_assoc]
    exact (congrArg _ (CdgaHom.tensorLift_comp_inclB _ _)).trans
      ((CdgaHom.tensorLift_comp_inclB _ _).trans (CdgaHom.tensorLift_comp_inclB _ _).symm)
  · rw [CdgaHom.comp_assoc]
    refine (congrArg _ (CdgaHom.tensorLift_comp_inclA _ _)).trans
      (.trans ?_ (CdgaHom.tensorLift_comp_inclA _ _).symm)
    refine centralExtension_hom_ext D (fun a ↦ ?_) ?_ ?_
    · rw [CdgaHom.comp_toAlgHom_apply, unpointedCylinder_ceFunctions, extendedCylinder_one_tm,
        unpointedCylinder_ceFunctions, unpointedCylinder_ceFunctions]
    · rw [CdgaHom.comp_toAlgHom_apply, unpointedCylinder_ceEpsilon, extendedCylinder_one_tm,
        unpointedCylinder_ceEpsilon, unpointedCylinder_ceEpsilon]
    · rw [CdgaHom.comp_toAlgHom_apply, unpointedCylinder_ceEta, map_add, map_smul,
        extendedCylinder_one_tm, extendedCylinder_cylinderForm, unpointedCylinder_ceEta,
        unpointedCylinder_ceEta, add_smul, add_assoc]

/-- **The extended cylinder is invertible.** The inverse is the extended cylinder for `-c`. -/
theorem bijective_extendedCylinder : Function.Bijective (extendedCylinder D hx c).toAlgHom := by
  have h (c : k) (y : TAlg (formCdga k 1) (ceCdga (centralExtension D).str)) :
      (extendedCylinder D hx (-c)).toAlgHom ((extendedCylinder D hx c).toAlgHom y) = y := by
    have e := CdgaHom.congr_apply ((extendedCylinder_comp D hx (-c) c).trans
      ((congrArg _ (neg_add_cancel c)).trans (extendedCylinder_zero D hx))) y
    exact e
  refine Function.bijective_iff_has_inverse.2
    ⟨(extendedCylinder D hx (-c)).toAlgHom, h c, fun y ↦ ?_⟩
  have e := h (-c) y
  rwa [neg_neg] at e

end Values

/-! ### The cylinder is not pointed, and the automorphisms are not homotopic -/

omit [CharZero k] in
/-- If a function `x` is different from zero, then so is the form `dt ⊗ x`. -/
theorem d_coordForm_tm_ne_zero {x : A} (hx : x ≠ 0) :
    tm (formCdga k 1) (Cdga.ofComm k A) ((formCdga k 1).d (coordForm k 1 1)) x ≠ 0 := by
  let l : Form k 1 →ₗ[k] k := LinearMap.proj 0 ∘ₗ LinearMap.snd k (Fin 1 → k) (Fin 1 → k) ∘ₗ
    letter (formGr k 1)
  have hl : l ((formCdga k 1).d (coordForm k 1 1)) = 1 := by
    have h : coordForm k 1 1 = ι (formGr k 1) (Pi.single 0 1, 0) := coordForm_succ k 1 0
    rw [h, formCdga_d_ι]
    change (letter (formGr k 1) (ι (formGr k 1) (0, Pi.single 0 1))).2 0 = 1
    rw [letter_ι]
    simp
  intro h
  have h' := congrArg (coordL l) h
  rw [coordL_tm, hl, one_smul, map_zero] at h'
  exact hx h'

section Main

variable [Nontrivial A] {x : A} (hx : D x = 1)

omit [CharZero k] in
include hx in
/-- A function `x` with `D x = 1` is different from zero. -/
theorem ne_zero_of_apply_eq_one : x ≠ 0 := by
  rintro rfl
  rw [map_zero] at hx
  exact zero_ne_one hx

/-- **The cylinder is not pointed.** The augmentations of the Chevalley–Eilenberg algebras do not
commute with the cylinder for `c = 1`, because the augmented value on `η` is `dt ⊗ x`. -/
theorem unpointedCylinder_not_pointed :
    (CdgaHom.lTensor (formCdga k 1) (ceAug (centralExtension D).str)).comp
      (unpointedCylinder D hx 1) ≠
        (inclA (formCdga k 1) (Cdga.ofComm k A)).comp (ceAug (centralExtension D).str) := by
  intro h
  have h₁ := CdgaHom.congr_apply h (ceEta D)
  have h₂ : (ceAug (centralExtension D).str).toAlgHom (ceEta D) = 0 :=
    (ceAug_ofCochain _ _).trans (linearCochain_apply_one _ _)
  rw [CdgaHom.comp_toAlgHom_apply, CdgaHom.comp_toAlgHom_apply, h₂, map_zero,
    lTensor_ceAug_unpointedCylinder_ceEta, one_smul] at h₁
  exact d_coordForm_tm_ne_zero (ne_zero_of_apply_eq_one D hx) h₁

end Main

/-- **The automorphisms for different functions are not homotopic.** The mapping space from the
central extension to itself is discrete, because the central extension is concentrated in degree
`-1`. -/
theorem homotopic_shear_iff {c c' : A} :
    Homotopic (shear D c).hom (shear D c').hom ↔ c = c' :=
  (homotopic_iff_eq (isConnective_centralExtension D)
    fun _ hi ↦ centralExtension_gr_eq_bot D hi.ne).trans (shear_hom_injective D).eq_iff

/-- The automorphisms for different functions are not joined by a pointed polynomial cylinder. -/
theorem joinedByCylinder_shear_iff {c c' : A} :
    JoinedByCylinder (shear D c).hom (shear D c').hom ↔ c = c' :=
  (nonempty_edge_iff_joinedByCylinder (isConnective_centralExtension D)
    (isDegreewiseFinite_centralExtension D) (isConnective_centralExtension D)
    (isDegreewiseFinite_centralExtension D)).symm.trans
      ((nonempty_edge_iff_eq (isConnective_centralExtension D)
        fun _ hi ↦ centralExtension_gr_eq_bot D hi.ne).trans (shear_hom_injective D).eq_iff)

/-- **The automorphisms for different functions are different in the localization.** Let `L` be a
localization functor of the category of the connective `L∞`-algebroids over `A` at the weak
equivalences. The images under `L` of the automorphisms for the functions `c` and `c'` are equal
only if `c = c'`. -/
theorem localization_map_shear_iff {C : Type w} [Category.{v} C] (L : ConnectiveAlgebroid k A ⥤ C)
    [L.IsLocalization (weakEquivalences k A)] {c c' : A} :
    L.map (X := ⟨_, isConnective_centralExtension D⟩) (Y := ⟨_, isConnective_centralExtension D⟩)
        (ObjectProperty.homMk (shear D c).hom) =
      L.map (X := ⟨_, isConnective_centralExtension D⟩) (Y := ⟨_, isConnective_centralExtension D⟩)
        (ObjectProperty.homMk (shear D c').hom) ↔ c = c' :=
  (localization_map_eq_iff L (X := ⟨_, isConnective_centralExtension D⟩) _ _).trans
    (homotopic_shear_iff D)

end Cylinder

/-! ### Pointedness cannot be omitted -/

section Relation

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
  {X Y : LInfAlgebroidCat (Cdga.ofComm k A)}

/-- **Polynomial cylinders without the condition on the augmentation.** This is the relation
`HolFol.LInfAlgebroidCat.JoinedByCylinder` without the condition that the cylinder is pointed: there
is a homomorphism `H` of dg algebras from the Chevalley–Eilenberg algebra of `Y` to the tensor
product of the polynomial forms on the interval and the Chevalley–Eilenberg algebra of `X` which
satisfies `H a = 1 ⊗ a` for all functions `a` and whose values at the end points `0` and `1` of the
interval are the pull-backs of cochains along `F` and along `G`. -/
def JoinedByUnpointedCylinder (F G : X ⟶ Y) : Prop :=
  ∃ H : CdgaHom (ceCdga Y.str) ((formCdga k 1).tensor (ceCdga X.str)),
    (∀ a, H.toAlgHom ((ceFunctions Y.str).toAlgHom a) =
      tm (formCdga k 1) (ceCdga X.str) 1 ((ceFunctions X.str).toAlgHom a)) ∧
    (evalHom (formVertex k 1 0) (ceCdga X.str)).comp H = cePull F ∧
    (evalHom (formVertex k 1 1) (ceCdga X.str)).comp H = cePull G

/-- **Homotopic morphisms are joined by chains of pointed polynomial cylinders.** Let `X` and `Y` be
`L∞`-algebroids in negative degrees which are finitely generated in each degree, and let `Y` be
projective. Two morphisms from `X` to `Y` are homotopic if and only if they are joined by a finite
chain of pointed polynomial cylinders, where every cylinder can have either direction. If `X` is
projective too, then one cylinder is enough
(`HolFol.LInfAlgebroidCat.homotopic_iff_joinedByCylinder`). -/
theorem homotopic_iff_eqvGen_joinedByCylinder [Module.Projective A Y.carrier]
    (hX : X.IsConnective) (hX' : X.IsDegreewiseFinite) (hY : Y.IsConnective)
    (hY' : Y.IsDegreewiseFinite) {F G : X ⟶ Y} :
    Homotopic F G ↔ Relation.EqvGen JoinedByCylinder F G :=
  Eq.to_iff <| congrArg (fun r : (X ⟶ Y) → (X ⟶ Y) → Prop ↦ Relation.EqvGen r F G) <|
    funext₂ fun _ _ ↦ propext (nonempty_edge_iff_joinedByCylinder hX hX' hY hY')

/-- A pointed polynomial cylinder is a polynomial cylinder. -/
theorem JoinedByCylinder.joinedByUnpointedCylinder {F G : X ⟶ Y} (h : JoinedByCylinder F G) :
    JoinedByUnpointedCylinder F G :=
  let ⟨H, h₁, _, h₃, h₄⟩ := h
  ⟨H, h₁, h₃, h₄⟩

/-- If `D x = 1`, then the automorphisms for the constant functions `0` and `c` are joined by a
polynomial cylinder which is not necessarily pointed. -/
theorem joinedByUnpointedCylinder_shear (D : Derivation k A A) {x : A} (hx : D x = 1) (c : k) :
    JoinedByUnpointedCylinder (shear D 0).hom (shear D (algebraMap k A c)).hom :=
  ⟨unpointedCylinder D hx c, unpointedCylinder_ceFunctions D hx c,
    evalHom_zero_comp_unpointedCylinder D hx c, evalHom_one_comp_unpointedCylinder D hx c⟩

end Relation

/-- **Pointedness cannot be omitted.** Let `A ≠ 0` be a commutative algebra over a field of
characteristic zero with a derivation `D` and an element `x` with `D x = 1`. Let `L` be the central
extension `HolFol.LInfAlgebroidCat.centralExtension D`, and let `F₀` and `F₁` be its strict
automorphisms `(f, u) ↦ (f, u)` and `(f, u) ↦ (f, u + f)`. There is a homomorphism `H` of dg
algebras from the Chevalley–Eilenberg algebra of `L` to its tensor product with the polynomial forms
on the interval with the following properties.

* `H` is the identity on functions, and its values on the coordinates are `H ε = 1 ⊗ ε` and
  `H η = 1 ⊗ η + t ⊗ ε + dt ⊗ x`.
* The values of `H` at the end points are the pull-backs of cochains along `F₀` and along `F₁`.
* The extension of `H` to a homomorphism which is linear over the polynomial forms is bijective.
* The augmented value of `H` on `η` is `dt ⊗ x`, which is different from zero. So `H` is not
  pointed.

But `F₀` and `F₁` are different, they are not homotopic, and there is no pointed polynomial cylinder
from `F₀` to `F₁`. By `HolFol.LInfAlgebroidCat.homotopic_iff_eqvGen_joinedByCylinder` no finite
chain of pointed polynomial cylinders joins `F₀` and `F₁`. Their images in the localization at the
weak equivalences are different by `HolFol.LInfAlgebroidCat.localization_map_shear_iff`. The module
`L` is free of rank two and concentrated in degree `-1`. -/
theorem exists_unpointedCylinder {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [Nontrivial A] (D : Derivation k A A) {x : A} (hx : D x = 1) :
    (∃ H : CdgaHom (ceCdga (centralExtension D).str)
        ((formCdga k 1).tensor (ceCdga (centralExtension D).str)),
      (∀ a, H.toAlgHom ((ceFunctions (centralExtension D).str).toAlgHom a) =
        tm (formCdga k 1) (ceCdga (centralExtension D).str) 1
          ((ceFunctions (centralExtension D).str).toAlgHom a)) ∧
      H.toAlgHom (ceEpsilon D) =
        tm (formCdga k 1) (ceCdga (centralExtension D).str) 1 (ceEpsilon D) ∧
      H.toAlgHom (ceEta D) =
        tm (formCdga k 1) (ceCdga (centralExtension D).str) 1 (ceEta D) +
          (tm (formCdga k 1) (ceCdga (centralExtension D).str) (coordForm k 1 1) (ceEpsilon D) +
            tm (formCdga k 1) (ceCdga (centralExtension D).str)
              ((formCdga k 1).d (coordForm k 1 1))
              ((ceFunctions (centralExtension D).str).toAlgHom x)) ∧
      (evalHom (formVertex k 1 0) (ceCdga (centralExtension D).str)).comp H =
        cePull (shear D 0).hom ∧
      (evalHom (formVertex k 1 1) (ceCdga (centralExtension D).str)).comp H =
        cePull (shear D 1).hom ∧
      Function.Bijective ((inclB (formCdga k 1) (ceCdga (centralExtension D).str)).tensorLift
        H).toAlgHom ∧
      (CdgaHom.lTensor (formCdga k 1) (ceAug (centralExtension D).str)).toAlgHom
        (H.toAlgHom (ceEta D)) =
          tm (formCdga k 1) (Cdga.ofComm k A) ((formCdga k 1).d (coordForm k 1 1)) x ∧
      tm (formCdga k 1) (Cdga.ofComm k A) ((formCdga k 1).d (coordForm k 1 1)) x ≠ 0) ∧
    (shear D 0).hom ≠ (shear D 1).hom ∧ ¬ Homotopic (shear D 0).hom (shear D 1).hom ∧
    ¬ JoinedByCylinder (shear D 0).hom (shear D 1).hom := by
  refine ⟨⟨unpointedCylinder D hx 1, unpointedCylinder_ceFunctions D hx 1,
    unpointedCylinder_ceEpsilon D hx 1, ?_, evalHom_zero_comp_unpointedCylinder D hx 1, ?_,
    bijective_extendedCylinder D hx 1, ?_,
    d_coordForm_tm_ne_zero (ne_zero_of_apply_eq_one D hx)⟩,
    fun h ↦ zero_ne_one (shear_hom_injective D h), fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [unpointedCylinder_ceEta, one_smul]
    rfl
  · rw [evalHom_one_comp_unpointedCylinder, map_one]
  · rw [lTensor_ceAug_unpointedCylinder_ceEta, one_smul]
  · exact zero_ne_one ((homotopic_shear_iff D).1 h)
  · exact zero_ne_one ((joinedByCylinder_shear_iff D).1 h)

end LInfAlgebroidCat

end HolFol
