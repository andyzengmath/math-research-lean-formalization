module

public import HolFol.CochainCdga
public import HolFol.FormHomotopy
import HolFol.Derivations

/-!
# The cylinder of cochains over the interval

Let `X` be an `L∞`-algebroid in negative degrees over a commutative algebra `A`, and let `Ω` be the
dg algebra of polynomial forms on the interval. We show that the Chevalley–Eilenberg algebra of the
scalar extension `Ω ⊗ X` is a cylinder on the Chevalley–Eilenberg algebra of `X`
(`HolFol.LInfAlgebroidCat.ceCylinder`). Its elements are families of cochains on `X` over the
interval, and the coefficients of the families are the polynomial forms on the interval. As an
application, the pull-backs of cochains along homotopic `L∞`-morphisms are joined by a pointed
polynomial cylinder (`HolFol.LInfAlgebroidCat.pointedPolynomialHomotopic_cePull`).

**Families of cochains.** Let `𝓑` be a dg algebra of parameters, for example `Ω`, and let `𝓦` be a
module over a dg algebra `𝓐`. A cochain on `𝓑 ⊗ 𝓦` is multilinear over `𝓑 ⊗ 𝓐`. So it is determined
by its values on the words of `𝓦`. These values are elements of `𝓑 ⊗ 𝓐`, and they can be prescribed
(`HolFol.cochainsTensorEquiv`). In other words, a cochain on `𝓑 ⊗ 𝓦` is the same as a cochain on `𝓦`
with coefficients in `𝓑` (`HolFol.paramCochains`), and we consider it as a family of cochains on `𝓦`
with the parameters `𝓑`. We define the operations by their values on the words `c` of `𝓦`.

* `HolFol.ceConst`: the constant family of a cochain `φ` has the values `1 ⊗ φ c`.
* `HolFol.ceEval`: let `ε` be a point of `𝓑`, for example an end point of the interval. The value of
  a family `φ` at `ε` is the cochain with the values `(φ c)(ε)`.
* `HolFol.ceContr`: a linear map `η` of degree `-1` on `𝓑` is applied to the coefficients, so that
  the image of `φ` has the values `(η ⊗ 1) (φ c)`.
* `HolFol.ceFil`: the part `r` of the filtration consists of the families which vanish on all words
  `c` of degree greater than `-r`. If `𝓐` is an algebra in degree zero, then a cochain on `𝓦` of
  degree `n` can be nonzero only on words of degree `-n`. So the part `r` consists of the families
  of cochains of degree at least `r`, where the degree of the coefficients is not counted.

**The homotopy formula.** The constant families and the values at a point are homomorphisms of dg
algebras. Suppose that `η` contracts the parameters to the point `ε`, that is, `d η + η d` is the
difference of the identity and the value at `ε`. Then the same formula holds for the families of
cochains (`HolFol.ceCdga_d_ceContr_add`). To see this, we compare the values on the words of `𝓦`.
The brackets of these words do not contain the parameters. So the terms with brackets cancel,
because the degrees of a family and of its image under `η` differ by one. The terms with the anchor
give the formula for `η` (`HolFol.tensor_Q_tensorMapLeft_add`). For polynomial forms on a simplex
there is a contraction to every vertex (`HolFol.vertexHomotopy`). On the interval it is the
integration from an end point.

**Pull-backs.** Let `K` be an `L∞`-morphism from `𝓑 ⊗ s` to `𝓑 ⊗ t` with the parameters `𝓑`. We pull
back the constant families of cochains on `t` along `K` and get a homomorphism `HolFol.ceFamily K`
from the Chevalley–Eilenberg algebra of `t` to the families of cochains on `s`. If `𝓑` is the
algebra `Ω`, then `K` is an edge of the mapping space, and `HolFol.ceFamily K` is a homomorphism to
the cylinder.

* `HolFol.ceEval_comp_ceFamily`: its value at a point of `𝓑`, for example at an end point of the
  interval, is the pull-back along the value of `K` at this point, because the values at a point
  commute with pull-backs (`HolFol.ceEval_cePull`).
* `HolFol.LInfAlgebroidCat.isPointed_ceFamily`: over the interval it is pointed. A function is a
  constant cochain, and its pull-back is the same constant cochain. A cochain on `Y` of positive
  degree vanishes on the empty word, and the map of coalgebras of `K` preserves the empty word. So
  the image of the cochain vanishes on the words of `X` of degree zero, which are the multiples of
  the empty word.
-/

@[expose] public section

namespace HolFol

open CategoryTheory DirectSum GSym TensorProduct SimplicialCategory

/-! ### Products and differentials under maps of words -/

section Compare

section

variable {k A A' V V' : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
  [AddCommGroup V] [Module k V] {𝒱 : ℤ → Submodule k V} [Decomposition 𝒱] [AddCommGroup V']
  [Module k V'] {𝒱' : ℤ → Submodule k V'} [Decomposition 𝒱']

/-- Let `p` be a map of letters, and let `κ` be a multiplicative map of values. If `φ` and `ψ`
correspond to `φ'` and `ψ'` under these maps, then so do their products. -/
theorem cup_map {κ : A →ₗ[k] A'} {p : V →ₗ[k] V'} (hp : ∀ i, ∀ x ∈ 𝒱 i, p x ∈ 𝒱' i)
    (hκ : ∀ a b, κ (a * b) = κ a * κ b) {φ ψ : GSym 𝒱 →ₗ[k] A} {φ' ψ' : GSym 𝒱' →ₗ[k] A'}
    (hφ : ∀ c, κ (φ c) = φ' (GSym.map p hp c)) (hψ : ∀ c, κ (ψ c) = ψ' (GSym.map p hp c)) (m : ℤ)
    (c : GSym 𝒱) : κ (cup m φ ψ c) = cup m φ' ψ' (GSym.map p hp c) := by
  have h : κ ∘ₗ LinearMap.mul' k A ∘ₗ TensorProduct.map (φ ∘ₗ sg (GSym.gr 𝒱) m) ψ =
      (LinearMap.mul' k A' ∘ₗ TensorProduct.map (φ' ∘ₗ sg (GSym.gr 𝒱') m) ψ') ∘ₗ
        TensorProduct.map (GSym.map p hp).toLinearMap (GSym.map p hp).toLinearMap :=
    TensorProduct.ext' fun u v ↦ by
      change κ (φ (sg (GSym.gr 𝒱) m u) * ψ v) =
        φ' (sg (GSym.gr 𝒱') m (GSym.map p hp u)) * ψ' (GSym.map p hp v)
      rw [hκ, hφ, hψ, map_sg]
  refine (LinearMap.congr_fun h (comul c)).trans ?_
  exact congrArg (LinearMap.mul' k A' ∘ₗ TensorProduct.map (φ' ∘ₗ sg (GSym.gr 𝒱') m) ψ')
    (comul_map p hp c).symm

/-- If `φ` vanishes on the words of degree greater than `i`, and `ψ` vanishes on the words of degree
greater than `j`, then their product vanishes on the words of degree greater than `i + j`. -/
theorem cup_eq_zero_of_mem_gr {φ ψ : GSym 𝒱 →ₗ[k] A} {i j : ℤ}
    (hφ : ∀ m, i < m → ∀ c ∈ GSym.gr 𝒱 m, φ c = 0) (hψ : ∀ m, j < m → ∀ c ∈ GSym.gr 𝒱 m, ψ c = 0)
    (n : ℤ) {m : ℤ} (hm : i + j < m) {c : GSym 𝒱} (hc : c ∈ GSym.gr 𝒱 m) : cup n φ ψ c = 0 := by
  have h : cup n φ ψ c = TensorProduct.lift ((LinearMap.mul k A ∘ₗ φ ∘ₗ sg (GSym.gr 𝒱) n).compl₂ ψ)
      (comul c) :=
    LinearMap.congr_fun (f := LinearMap.mul' k A ∘ₗ TensorProduct.map (φ ∘ₗ sg (GSym.gr 𝒱) n) ψ)
      (g := TensorProduct.lift ((LinearMap.mul k A ∘ₗ φ ∘ₗ sg (GSym.gr 𝒱) n).compl₂ ψ))
      (TensorProduct.ext' fun _ _ ↦ rfl) (comul c)
  rw [h, ← Submodule.mem_bot k]
  refine lift_comul_mem_gr hc _ ⊥ fun a b hab u hu v hv ↦ ?_
  rw [Submodule.mem_bot]
  change φ (sg (GSym.gr 𝒱) n u) * ψ v = 0
  rcases lt_or_ge i a with ha | ha
  · rw [hφ a ha _ (sg_mem hu n), zero_mul]
  · rw [hψ b (by lia) v hv, mul_zero]

end

variable {k A A' W W' : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
  {𝓐 : Cdga k A} {𝓐' : Cdga k A'} [AddCommGroup W] [Module k W] [Module A W] [AddCommGroup W']
  [Module k W'] [Module A' W'] {𝓦 : GrModule 𝓐 W} {𝓦' : GrModule 𝓐' W'}

/-- Let `p` be a map of letters, and let `κ` be a map of values. Suppose that they are compatible
with the brackets and the anchors. If `φ` corresponds to `φ'` under these maps, then so do their
differentials. -/
theorem ceD_map {κ : A →ₗ[k] A'} {p : W →ₗ[k] W'} (hp : ∀ i, ∀ x ∈ 𝓦.gr i, p x ∈ 𝓦'.gr i)
    (s : PreLInfAlgebroid 𝓦) (t : PreLInfAlgebroid 𝓦')
    (hq : ∀ c, p (s.q c) = t.q (GSym.map p hp c))
    (hQ : ∀ a c, κ (s.Q a c) = t.Q (κ a) (GSym.map p hp c)) {φ : GSym 𝓦.gr →ₗ[k] A}
    {φ' : GSym 𝓦'.gr →ₗ[k] A'} (hφ : ∀ c, κ (φ c) = φ' (GSym.map p hp c)) (n : ℤ)
    (c : GSym 𝓦.gr) : κ (s.ceD n φ c) = t.ceD n φ' (GSym.map p hp c) := by
  rw [s.ceD_apply, t.ceD_apply, map_sub, map_units_smul, hφ, map_coder p hp hq,
    ins_map p hp κ κ hφ hQ]

end Compare

/-! ### Cochains with coefficients in the parameters -/

section Families

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝓐 : Cdga k A} {W : Type*} [AddCommGroup W] [Module k W] [Module A W]

attribute [local instance] ParamExt.smulCommClass_tAlg ParamExt.smulCommClass_units_tAlg
  ParamExt.isScalarTower_tAlg

/-- The cochains of degree `n` on `𝓦` with coefficients in `𝓑`: the linear maps from the words of
`𝓦` to `𝓑 ⊗ 𝓐` which are homogeneous of degree `n` and multilinear over `𝓐`. They are families of
cochains on `𝓦` with the parameters `𝓑`. -/
def paramCochains (𝓑 : Cdga k B) (𝓦 : GrModule 𝓐 W) (n : ℤ) :
    Submodule k (GSym 𝓦.gr →ₗ[k] TAlg 𝓑 𝓐) where
  carrier := {f | IsHomog (GSym.gr 𝓦.gr) (𝓑.tensor 𝓐).gr n f ∧ ∀ i, ∀ a ∈ 𝓐.gr i, ∀ x c,
    f (ι 𝓦.gr (a • x) * c) = (n * i).negOnePow • (tm 𝓑 𝓐 1 a * f (ι 𝓦.gr x * c))}
  add_mem' h h' := ⟨h.1.add h'.1, fun i a ha x c ↦ by
    rw [LinearMap.add_apply, LinearMap.add_apply, h.2 i a ha, h'.2 i a ha, mul_add, smul_add]⟩
  zero_mem' := ⟨isHomog_zero n, fun i a ha x c ↦ by
    rw [LinearMap.zero_apply, LinearMap.zero_apply, mul_zero, smul_zero]⟩
  smul_mem' r f h := ⟨h.1.smul r, fun i a ha x c ↦ by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, h.2 i a ha, mul_smul_comm, smul_comm r]⟩

variable [IsScalarTower k A W] {𝓑 : Cdga k B} {𝓦 : GrModule 𝓐 W} {n : ℤ}

/-- The restriction of a cochain on `𝓑 ⊗ 𝓦` to the words of `𝓦` is a cochain with coefficients
in `𝓑`. -/
theorem comp_incS_mem_paramCochains {φ : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐}
    (hφ : φ ∈ cochains (𝓦.tensor 𝓑) n) :
    φ ∘ₗ (incS 𝓑 𝓦).toLinearMap ∈ paramCochains 𝓑 𝓦 n := by
  refine ⟨fun i c hc ↦ hφ.1 i _ (map_mem_wt _ (fun _ _ hx ↦ tmk_one_mem hx) _ hc),
    fun i a ha x c ↦ ?_⟩
  change φ (incS 𝓑 𝓦 _) = _ • (_ * φ (incS 𝓑 𝓦 _))
  rw [ParamExt.incS_ι_mul, ParamExt.incS_ι_mul, ← ParamExt.one_tm_smul_one_tmk,
    hφ.2 (ParamExt.one_tm_mem ha)]
  rfl

variable (𝓑 𝓦 n) in
/-- The extension of a map with values in `𝓑 ⊗ 𝓐` from the words of `𝓦` to the words of `𝓑 ⊗ 𝓦`. It
is linear over the parameters `𝓑`, with the signs for maps of degree `n`. -/
noncomputable def cochainExt :
    (GSym 𝓦.gr →ₗ[k] TAlg 𝓑 𝓐) →ₗ[k] GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐 :=
  ParamExt.parExt (𝓑 := 𝓑) (ParamExt.parAct 𝓐 (TAlg 𝓑 𝓐) (.id 𝓑)) n

/-- The extension of `f` agrees with `f` on the words of `𝓦`. -/
theorem cochainExt_incS (f : GSym 𝓦.gr →ₗ[k] TAlg 𝓑 𝓐) (c : GSym 𝓦.gr) :
    cochainExt 𝓑 𝓦 n f (incS 𝓑 𝓦 c) = f c :=
  ParamExt.parExt_incS (𝓑 := 𝓑) (ρ := ParamExt.parAct 𝓐 (TAlg 𝓑 𝓐) (.id 𝓑))
    (ParamExt.parAct_one _) n f c

/-- The extension of a cochain with coefficients in `𝓑` is a cochain on `𝓑 ⊗ 𝓦`. -/
theorem cochainExt_mem_cochains {f : GSym 𝓦.gr →ₗ[k] TAlg 𝓑 𝓐} (hf : f ∈ paramCochains 𝓑 𝓦 n) :
    cochainExt 𝓑 𝓦 n f ∈ cochains (𝓦.tensor 𝓑) n :=
  ⟨ParamExt.isHomog_parExt_parAct (fun ha hx ↦ ParamExt.mul_mem_gr ha hx) hf.1,
    ParamExt.isLin_parExt hf.2⟩

/-- A cochain on `𝓑 ⊗ 𝓦` is the extension of its restriction to the words of `𝓦`. -/
theorem cochainExt_comp_incS {φ : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐}
    (hφ : φ ∈ cochains (𝓦.tensor 𝓑) n) :
    cochainExt 𝓑 𝓦 n (φ ∘ₗ (incS 𝓑 𝓦).toLinearMap) = φ :=
  isLin_tensor_ext (cochainExt_mem_cochains (comp_incS_mem_paramCochains hφ)).2 hφ.2 fun c ↦
    cochainExt_incS _ c

variable (𝓑 𝓦 n) in
/-- **Cochains on `𝓑 ⊗ 𝓦` are cochains on `𝓦` with coefficients in `𝓑`.** A cochain on `𝓑 ⊗ 𝓦` is
determined by its values on the words of `𝓦`, and these values can be prescribed. -/
noncomputable def cochainsTensorEquiv :
    cochains (𝓦.tensor 𝓑) n ≃ₗ[k] paramCochains 𝓑 𝓦 n where
  toFun φ := ⟨φ ∘ₗ (incS 𝓑 𝓦).toLinearMap, comp_incS_mem_paramCochains φ.2⟩
  map_add' _ _ := Subtype.ext (LinearMap.add_comp _ _ _)
  map_smul' _ _ := Subtype.ext (LinearMap.smul_comp _ _ _)
  invFun f := ⟨cochainExt 𝓑 𝓦 n f, cochainExt_mem_cochains f.2⟩
  left_inv φ := Subtype.ext (cochainExt_comp_incS φ.2)
  right_inv _ := Subtype.ext (LinearMap.ext (cochainExt_incS _))

theorem cochainsTensorEquiv_apply (φ : cochains (𝓦.tensor 𝓑) n) (c : GSym 𝓦.gr) :
    (cochainsTensorEquiv 𝓑 𝓦 n φ : GSym 𝓦.gr →ₗ[k] TAlg 𝓑 𝓐) c =
      (φ : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐) (incS 𝓑 𝓦 c) := rfl

theorem cochainsTensorEquiv_symm_incS (f : paramCochains 𝓑 𝓦 n) (c : GSym 𝓦.gr) :
    ((cochainsTensorEquiv 𝓑 𝓦 n).symm f : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐) (incS 𝓑 𝓦 c) =
      (f : GSym 𝓦.gr →ₗ[k] TAlg 𝓑 𝓐) c := cochainExt_incS _ c

end Families

/-! ### Constant families and values at a point -/

section ConstEval

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝓐 : Cdga k A} {𝓑 : Cdga k B} {W : Type*} [AddCommGroup W] [Module k W] [Module A W]
  [IsScalarTower k A W]

section

variable {𝓦 : GrModule 𝓐 W} {n : ℤ}

omit [IsScalarTower k A W] in
/-- If `φ` is a cochain on `𝓦`, then the map `c ↦ 1 ⊗ φ c` is a cochain with coefficients
in `𝓑`. -/
theorem one_tm_comp_mem_paramCochains {φ : GSym 𝓦.gr →ₗ[k] A} (hφ : φ ∈ cochains 𝓦 n) :
    tm 𝓑 𝓐 1 ∘ₗ φ ∈ paramCochains 𝓑 𝓦 n :=
  ⟨fun i c hc ↦ ParamExt.one_tm_mem (hφ.1 i c hc), fun i a ha x c ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hφ.2 ha, map_units_smul, smul_eq_mul,
      ParamExt.one_tm_mul_one_tm]⟩

variable (𝓑 𝓦 n) in
/-- The constant family of a cochain `φ` of degree `n` on `𝓦`: the cochain on `𝓑 ⊗ 𝓦` with the value
`1 ⊗ φ c` on the words `c` of `𝓦`. -/
noncomputable def constFamily : cochains 𝓦 n →ₗ[k] cochains (𝓦.tensor 𝓑) n :=
  (cochainExt 𝓑 𝓦 n ∘ₗ LinearMap.compRight k (tm 𝓑 𝓐 1)).restrict fun _ hφ ↦
    cochainExt_mem_cochains (one_tm_comp_mem_paramCochains hφ)

theorem constFamily_incS (φ : cochains 𝓦 n) (c : GSym 𝓦.gr) :
    (constFamily 𝓑 𝓦 n φ : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐) (incS 𝓑 𝓦 c) =
      tm 𝓑 𝓐 1 ((φ : GSym 𝓦.gr →ₗ[k] A) c) := cochainExt_incS _ c

/-- If `φ` is a family of cochains, then the map `c ↦ (φ c)(ε)` on the words `c` of `𝓦` is a cochain
on `𝓦`. -/
theorem evalHom_comp_mem_cochains (ε : 𝓑.Point) {φ : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐}
    (hφ : φ ∈ cochains (𝓦.tensor 𝓑) n) :
    algHomLin (evalHom ε 𝓐).toAlgHom ∘ₗ φ ∘ₗ (incS 𝓑 𝓦).toLinearMap ∈ cochains 𝓦 n := by
  have h := comp_incS_mem_paramCochains hφ
  have h' (a : A) (z : TAlg 𝓑 𝓐) : algHomLin (evalHom ε 𝓐).toAlgHom (tm 𝓑 𝓐 1 a * z) =
      a * algHomLin (evalHom ε 𝓐).toAlgHom z :=
    (map_mul (evalHom ε 𝓐).toAlgHom _ _).trans (congrArg (· * _) (evalHom_tm_one ε a))
  refine ⟨fun i c hc ↦ (evalHom ε 𝓐).map_mem (h.1 i c hc), fun i a ha x c ↦ ?_⟩
  refine (congrArg (algHomLin (evalHom ε 𝓐).toAlgHom) (h.2 i a ha x c)).trans ?_
  rw [map_units_smul, h']
  rfl

variable (𝓦 n) in
/-- The value at the point `ε` of a family `φ` of cochains of degree `n`: the cochain on `𝓦` with
the value `(φ c)(ε)` on the word `c`. -/
noncomputable def evalFamily (ε : 𝓑.Point) : cochains (𝓦.tensor 𝓑) n →ₗ[k] cochains 𝓦 n :=
  (LinearMap.compRight k (algHomLin (evalHom ε 𝓐).toAlgHom) ∘ₗ
    LinearMap.lcomp k (TAlg 𝓑 𝓐) (incS 𝓑 𝓦).toLinearMap).restrict fun _ ↦
      evalHom_comp_mem_cochains ε

theorem evalFamily_apply (ε : 𝓑.Point) (φ : cochains (𝓦.tensor 𝓑) n) (c : GSym 𝓦.gr) :
    (evalFamily 𝓦 n ε φ : GSym 𝓦.gr →ₗ[k] A) c = (evalHom ε 𝓐).toAlgHom
      ((φ : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐) (incS 𝓑 𝓦 c)) := rfl

/-- The defining formula for the value at the point `ε` of a family of cochains extends to all words
of `𝓑 ⊗ 𝓦`. The reason is that both sides are linear over `𝓑`, which acts through `ε`. -/
theorem evalFamily_evalS (ε : 𝓑.Point) (φ : cochains (𝓦.tensor 𝓑) n)
    (z : GSym (𝓦.tensor 𝓑).gr) : (evalHom ε 𝓐).toAlgHom
      ((φ : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐) z) =
        (evalFamily 𝓦 n ε φ : GSym 𝓦.gr →ₗ[k] A) (evalS ε 𝓦 z) := by
  obtain ⟨φ, hφ⟩ := φ
  let ρ : B →ₗ[k] Module.End k A := LinearMap.lsmul k A ∘ₗ ε.toAlgHom.toLinearMap
  refine LinearMap.congr_fun (f := algHomLin (evalHom ε 𝓐).toAlgHom ∘ₗ φ)
    (g := (evalFamily 𝓦 n ε ⟨φ, hφ⟩ : GSym 𝓦.gr →ₗ[k] A) ∘ₗ (evalS ε 𝓦).toLinearMap)
    (ParamExt.ParLin.ext (ρ := ρ) (m := n) (fun i b hb x c ↦ ?_) (fun i b hb x c ↦ ?_)
      fun c ↦ ?_) z
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, ParamExt.parLin_of_isLin hφ.2 hb,
      map_units_smul]
    refine congrArg _ ((map_mul (evalHom ε 𝓐).toAlgHom _ _).trans ?_)
    refine (congrArg (· * _) (evalHom_tm ε b (1 : A))).trans ?_
    rw [smul_mul_assoc, one_mul]
    rfl
  · change (evalFamily 𝓦 n ε ⟨φ, hφ⟩ : GSym 𝓦.gr →ₗ[k] A) (evalS ε 𝓦 _) =
      (n * i).negOnePow • ε.toAlgHom b •
        (evalFamily 𝓦 n ε ⟨φ, hφ⟩ : GSym 𝓦.gr →ₗ[k] A) (evalS ε 𝓦 _)
    rw [evalS_ι_mul, evalS_ι_mul, evalAt_tmk, evalAt_tmk_one, map_smul, smul_mul_assoc, map_smul]
    rcases eq_or_ne i 0 with rfl | hi
    · rw [mul_zero, Int.negOnePow_zero, one_smul]
    · rw [ε.eq_zero hi hb, zero_smul, smul_zero]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, evalS_incS]
    rfl

end

variable (𝓑) in
/-- A cochain on `𝓑 ⊗ 𝓦` is the constant family of `φ` if it has the value `1 ⊗ φ c` on every word
`c` of `𝓦`. -/
theorem eq_constFamily {𝓦 : GrModule 𝓐 W} {n : ℤ} {φ : cochains 𝓦 n}
    {ψ : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐} (hψ : ψ ∈ cochains (𝓦.tensor 𝓑) n)
    (h : ∀ c, tm 𝓑 𝓐 1 ((φ : GSym 𝓦.gr →ₗ[k] A) c) = ψ (incS 𝓑 𝓦 c)) :
    (constFamily 𝓑 𝓦 n φ : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐) = ψ :=
  isLin_tensor_ext (constFamily 𝓑 𝓦 n φ).2.2 hψ.2 fun c ↦
    (constFamily_incS φ c).trans (h c)

section Homs

variable {𝓦 : DGModule 𝓐 W} (s : LInfAlgebroid 𝓦.toGrModule) (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)

variable (𝓑) in
/-- **The constant families of cochains**, as a homomorphism of dg algebras from the cochains on `𝓦`
to the cochains on `𝓑 ⊗ 𝓦`. The image of `φ` has the value `1 ⊗ φ c` on the words `c` of `𝓦`. -/
noncomputable def ceConst : CdgaHom (ceCdga s) (ceCdga (s.tensor 𝓑 hs)) :=
  ceHom s (s.tensor 𝓑 hs) (constFamily 𝓑 𝓦.toGrModule)
    (eq_constFamily 𝓑 (constCochain_mem_cochains SetLike.GradedOne.one_mem) fun c ↦ by
      rw [constCochain_apply, constCochain_apply, map_smul, tm_one_one, incS, counit_map])
    (fun {n m} φ ψ ↦ eq_constFamily 𝓑
      (cup_mem_cochains (constFamily 𝓑 _ n φ).2 (constFamily 𝓑 _ m ψ).2) <|
        cup_map _ (fun a b ↦ (ParamExt.one_tm_mul_one_tm a b).symm)
          (fun c ↦ (constFamily_incS φ c).symm) (fun c ↦ (constFamily_incS ψ c).symm) m)
    fun {n} φ ↦ eq_constFamily 𝓑
      ((s.tensor 𝓑 hs).ceD_mem_cochains (constFamily 𝓑 _ n φ).2) <|
        ceD_map _ s.toPreLInfAlgebroid (s.tensor 𝓑 hs).toPreLInfAlgebroid
          (fun c ↦ ((s.tensor_spec 𝓑 hs).2.1 c).symm)
          (fun a c ↦ ((s.tensor_spec 𝓑 hs).2.2.1 a c).symm)
          (fun c ↦ (constFamily_incS φ c).symm) n

theorem ceConst_ofCochain {n : ℤ} (φ : cochains 𝓦.toGrModule n) :
    (ceConst 𝓑 s hs).toAlgHom (CEAlg.ofCochain n φ) =
      CEAlg.ofCochain n (constFamily 𝓑 𝓦.toGrModule n φ) := ceHom_ofCochain _ _ _ φ

/-- **The values at the point `ε` of the families of cochains**, as a homomorphism of dg algebras
from the cochains on `𝓑 ⊗ 𝓦` to the cochains on `𝓦`. The image of `φ` has the value `(φ c)(ε)` on
the words `c` of `𝓦`. -/
noncomputable def ceEval (ε : 𝓑.Point) : CdgaHom (ceCdga (s.tensor 𝓑 hs)) (ceCdga s) :=
  ceHom (s.tensor 𝓑 hs) s (fun n ↦ evalFamily 𝓦.toGrModule n ε)
    (LinearMap.ext fun c ↦ by
      rw [evalFamily_apply, constCochain_apply, constCochain_apply, incS, counit_map, map_smul,
        map_one])
    (fun {n m} φ ψ ↦ LinearMap.ext fun c ↦ by
      have h := cup_map (κ := algHomLin (evalHom ε 𝓐).toAlgHom) (evalAt_mem ε 𝓦.toGrModule)
        (map_mul (evalHom ε 𝓐).toAlgHom) (evalFamily_evalS ε φ) (evalFamily_evalS ε ψ) m
        (incS 𝓑 𝓦.toGrModule c)
      exact h.trans (congrArg _ (evalS_incS ε 𝓦.toGrModule c)))
    fun {n} φ ↦ LinearMap.ext fun c ↦ by
      have h := ceD_map (κ := algHomLin (evalHom ε 𝓐).toAlgHom) (evalAt_mem ε 𝓦.toGrModule)
        (s.tensor 𝓑 hs).toPreLInfAlgebroid s.toPreLInfAlgebroid
        (fun c ↦ (s.eval_q ε hs c).symm) (fun a c ↦ (s.eval_Q ε hs a c).symm)
        (evalFamily_evalS ε φ) n (incS 𝓑 𝓦.toGrModule c)
      exact h.trans (congrArg _ (evalS_incS ε 𝓦.toGrModule c))

theorem ceEval_ofCochain (ε : 𝓑.Point) {n : ℤ} (φ : cochains (𝓦.toGrModule.tensor 𝓑) n) :
    (ceEval s hs ε).toAlgHom (CEAlg.ofCochain n φ) =
      CEAlg.ofCochain n (evalFamily 𝓦.toGrModule n ε φ) := ceHom_ofCochain _ _ _ φ

/-- The value at a point of the constant family of `x` is `x`. -/
theorem ceEval_ceConst (ε : 𝓑.Point) (x : CEAlg 𝓦.toGrModule) :
    (ceEval s hs ε).toAlgHom ((ceConst 𝓑 s hs).toAlgHom x) = x := by
  have h : (ceEval s hs ε).comp (ceConst 𝓑 s hs) = .id (ceCdga s) := ceCdga_hom_ext fun n φ ↦ by
    change (ceEval s hs ε).toAlgHom ((ceConst 𝓑 s hs).toAlgHom (CEAlg.ofCochain n φ)) = _
    rw [ceConst_ofCochain, ceEval_ofCochain]
    refine congrArg _ (Subtype.ext (LinearMap.ext fun c ↦ ?_))
    rw [evalFamily_apply, constFamily_incS, evalHom_tm_one]
  exact congrArg (fun f : CdgaHom (ceCdga s) (ceCdga s) ↦ f.toAlgHom x) h

end Homs

end ConstEval

/-! ### Operators on the coefficients and the homotopy formula -/

section Contraction

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝓑 : Cdga k B} {𝓐 : Cdga k A} {W : Type*} [AddCommGroup W] [Module k W] [Module A W]
  [IsScalarTower k A W] {η : B →ₗ[k] B}

variable (𝓑 𝓐) in
/-- The linear map `b ⊗ a ↦ η b ⊗ a` on `𝓑 ⊗ 𝓐`, for a linear map `η` on the parameters. -/
noncomputable def tensorMapLeft (η : B →ₗ[k] B) : TAlg 𝓑 𝓐 →ₗ[k] TAlg 𝓑 𝓐 :=
  (GradedTensorProduct.of k 𝓑.gr 𝓐.gr).toLinearMap ∘ₗ LinearMap.rTensor A η ∘ₗ
    (GradedTensorProduct.of k 𝓑.gr 𝓐.gr).symm.toLinearMap

theorem tensorMapLeft_tm (η : B →ₗ[k] B) (b : B) (a : A) :
    tensorMapLeft 𝓑 𝓐 η (tm 𝓑 𝓐 b a) = tm 𝓑 𝓐 (η b) a := rfl

/-- If `η` has degree `m`, then its extension to `𝓑 ⊗ 𝓐` has degree `m`. -/
theorem isHomog_tensorMapLeft {m : ℤ} (hη : IsHomog 𝓑.gr 𝓑.gr m η) :
    IsHomog (𝓑.tensor 𝓐).gr (𝓑.tensor 𝓐).gr m (tensorMapLeft 𝓑 𝓐 η) := fun _ _ hx ↦
  map_mem_of_mem_tensorGr (tensorMapLeft 𝓑 𝓐 η) _ (fun _ _ hij b hb a ha ↦ by
    rw [tensorMapLeft_tm]
    exact tm_mem_tensorGr 𝓑 𝓐 (by omega) (hη _ _ hb) ha) hx

/-- The extension of an operator of degree `m` to `𝓑 ⊗ 𝓐` commutes with the elements of `𝓐` up to a
sign. -/
theorem tensorMapLeft_one_tm_mul {m : ℤ} (hη : IsHomog 𝓑.gr 𝓑.gr m η) {i : ℤ} {a : A}
    (ha : a ∈ 𝓐.gr i) (z : TAlg 𝓑 𝓐) : tensorMapLeft 𝓑 𝓐 η (tm 𝓑 𝓐 1 a * z) =
      (m * i).negOnePow • (tm 𝓑 𝓐 1 a * tensorMapLeft 𝓑 𝓐 η z) := by
  refine LinearMap.congr_fun (f := tensorMapLeft 𝓑 𝓐 η ∘ₗ tensorMulL 𝓑 𝓐 (tm 𝓑 𝓐 1 a))
    (g := (m * i).negOnePow • tensorMulL 𝓑 𝓐 (tm 𝓑 𝓐 1 a) ∘ₗ tensorMapLeft 𝓑 𝓐 η)
    (tm_ext fun j l b hb a' _ ↦ ?_) z
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, tensorMulL_apply, tensorMapLeft_tm]
  rw [tm_mul_tm ha hb, tm_mul_tm ha (hη _ _ hb), map_units_smul, tensorMapLeft_tm, one_mul, one_mul,
    negOnePow_smul_smul]
  congr 1; sign

/-- If the elements `η b` vanish at the point `ε`, then so do the elements in the image of the
extension of `η` to `𝓑 ⊗ 𝓐`. -/
theorem evalHom_tensorMapLeft {ε : 𝓑.Point} (hη : ∀ b, ε.toAlgHom (η b) = 0) (z : TAlg 𝓑 𝓐) :
    (evalHom ε 𝓐).toAlgHom (tensorMapLeft 𝓑 𝓐 η z) = 0 :=
  LinearMap.congr_fun (f := algHomLin (evalHom ε 𝓐).toAlgHom ∘ₗ tensorMapLeft 𝓑 𝓐 η) (g := 0)
    (tm_ext fun _ _ b _ a _ ↦ (evalHom_tm ε (η b) a).trans (by rw [hη, zero_smul]; rfl)) z

section Cochains

variable {𝓦 : GrModule 𝓐 W} {n : ℤ}

omit [IsScalarTower k A W] in
/-- An operator of degree `-1` on the coefficients lowers the degree of a cochain by one. -/
theorem tensorMapLeft_comp_mem_paramCochains (hη : IsHomog 𝓑.gr 𝓑.gr (-1) η)
    {f : GSym 𝓦.gr →ₗ[k] TAlg 𝓑 𝓐} (hf : f ∈ paramCochains 𝓑 𝓦 n) :
    tensorMapLeft 𝓑 𝓐 η ∘ₗ f ∈ paramCochains 𝓑 𝓦 (n - 1) := by
  refine ⟨fun i c hc ↦ ?_, fun i a ha x c ↦ ?_⟩
  · have h := isHomog_tensorMapLeft (𝓐 := 𝓐) hη _ _ (hf.1 i c hc)
    rwa [add_assoc] at h
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hf.2 i a ha, map_units_smul,
      tensorMapLeft_one_tm_mul hη ha, negOnePow_smul_smul]
    congr 1; sign

variable (𝓦 n) in
/-- The operator `η` of degree `-1`, applied to the coefficients of a family `φ` of cochains of
degree `n`. The image has the value `(η ⊗ 1) (φ c)` on the words `c` of `𝓦`, and its degree is
`n - 1`. -/
noncomputable def contrFamily (hη : IsHomog 𝓑.gr 𝓑.gr (-1) η) :
    cochains (𝓦.tensor 𝓑) n →ₗ[k] cochains (𝓦.tensor 𝓑) (n - 1) :=
  (cochainExt 𝓑 𝓦 (n - 1) ∘ₗ LinearMap.compRight k (tensorMapLeft 𝓑 𝓐 η) ∘ₗ
    LinearMap.lcomp k (TAlg 𝓑 𝓐) (incS 𝓑 𝓦).toLinearMap).restrict fun _ hφ ↦
      cochainExt_mem_cochains (tensorMapLeft_comp_mem_paramCochains hη
        (comp_incS_mem_paramCochains hφ))

theorem contrFamily_incS (hη : IsHomog 𝓑.gr 𝓑.gr (-1) η) (φ : cochains (𝓦.tensor 𝓑) n)
    (c : GSym 𝓦.gr) :
    (contrFamily 𝓦 n hη φ : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐) (incS 𝓑 𝓦 c) =
      tensorMapLeft 𝓑 𝓐 η ((φ : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐) (incS 𝓑 𝓦 c)) :=
  cochainExt_incS _ c

variable (𝓦) in
/-- The operator `η` of degree `-1` on the parameters, applied to the coefficients of the families
of cochains, as a linear map on the Chevalley–Eilenberg algebra of `𝓑 ⊗ 𝓦`. -/
noncomputable def ceContr (hη : IsHomog 𝓑.gr 𝓑.gr (-1) η) :
    CEAlg (𝓦.tensor 𝓑) →ₗ[k] CEAlg (𝓦.tensor 𝓑) :=
  CEAlg.lift fun n ↦ CEAlg.ofCochain (n - 1) ∘ₗ contrFamily 𝓦 n hη

theorem ceContr_ofCochain (hη : IsHomog 𝓑.gr 𝓑.gr (-1) η) (φ : cochains (𝓦.tensor 𝓑) n) :
    ceContr 𝓦 hη (CEAlg.ofCochain n φ) = CEAlg.ofCochain (n - 1) (contrFamily 𝓦 n hη φ) :=
  CEAlg.lift_ofCochain _ φ

end Cochains

section Identity

variable {𝓦 : DGModule 𝓐 W} (s : LInfAlgebroid 𝓦.toGrModule) (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)

/-- The anchor of `𝓑 ⊗ 𝓦` for an element `b ⊗ a` and a word `c` of `𝓦`. The differential of `b` only
occurs for the empty word. -/
theorem tensor_Q_tm_incS {i : ℤ} {b : B} (hb : b ∈ 𝓑.gr i) (a : A) (c : GSym 𝓦.gr) :
    (s.tensor 𝓑 hs).Q (tm 𝓑 𝓐 b a) (incS 𝓑 𝓦.toGrModule c) =
      counit 𝓦.gr c • tm 𝓑 𝓐 (𝓑.d b) a + i.negOnePow • tm 𝓑 𝓐 b (s.Q a c) := by
  have h := ParamExt.anchor_tm_mul (Q := (s.tensor 𝓑 hs).Q)
    (fun _ _ _ h _ h' ↦ (s.tensor 𝓑 hs).Q_mul h h') (ParamExt.tensor_Q_tm_one s hs) hb
    (tm 𝓑 𝓐 1 a) (incS 𝓑 𝓦.toGrModule c)
  rw [ParamExt.tm_one_mul_one_tm, (s.tensor_spec 𝓑 hs).2.2.1, ParamExt.tm_one_mul_one_tm,
    ParamExt.tm_one_mul_one_tm] at h
  rwa [incS, counit_map] at h

/-- Let `η` be a contraction of the parameters to the point `ε`. On nonempty words of `𝓦` the anchor
anticommutes with the extension of `η` to `𝓑 ⊗ 𝓐`, and on the empty word we get the formula for the
contraction. -/
theorem tensor_Q_tensorMapLeft_add {ε : 𝓑.Point} (hη : IsHomog 𝓑.gr 𝓑.gr (-1) η)
    (hd : ∀ b, 𝓑.d (η b) + η (𝓑.d b) = b - algebraMap k B (ε.toAlgHom b)) (z : TAlg 𝓑 𝓐)
    (c : GSym 𝓦.gr) :
    (s.tensor 𝓑 hs).Q (tensorMapLeft 𝓑 𝓐 η z) (incS 𝓑 𝓦.toGrModule c) +
      tensorMapLeft 𝓑 𝓐 η ((s.tensor 𝓑 hs).Q z (incS 𝓑 𝓦.toGrModule c)) =
        counit 𝓦.gr c • (z - tm 𝓑 𝓐 1 ((evalHom ε 𝓐).toAlgHom z)) := by
  refine LinearMap.congr_fun (f := (s.tensor 𝓑 hs).Q.flip (incS 𝓑 𝓦.toGrModule c) ∘ₗ
    tensorMapLeft 𝓑 𝓐 η + tensorMapLeft 𝓑 𝓐 η ∘ₗ (s.tensor 𝓑 hs).Q.flip (incS 𝓑 𝓦.toGrModule c))
    (g := counit 𝓦.gr c • (.id - tm 𝓑 𝓐 1 ∘ₗ algHomLin (evalHom ε 𝓐).toAlgHom))
    (tm_ext fun i j b hb a ha ↦ ?_) z
  have h : (evalHom ε 𝓐).toAlgHom (tm 𝓑 𝓐 b a) = ε.toAlgHom b • a := evalHom_tm ε b a
  change (s.tensor 𝓑 hs).Q (tm 𝓑 𝓐 (η b) a) (incS 𝓑 𝓦.toGrModule c) +
    tensorMapLeft 𝓑 𝓐 η ((s.tensor 𝓑 hs).Q (tm 𝓑 𝓐 b a) (incS 𝓑 𝓦.toGrModule c)) =
      counit 𝓦.gr c • (tm 𝓑 𝓐 b a - tm 𝓑 𝓐 1 ((evalHom ε 𝓐).toAlgHom (tm 𝓑 𝓐 b a)))
  have hi : (i + -1).negOnePow = -i.negOnePow := by
    rw [← sub_eq_add_neg, Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one]
  have e : tm 𝓑 𝓐 b a - tm 𝓑 𝓐 1 (ε.toAlgHom b • a) =
      tm 𝓑 𝓐 (𝓑.d (η b)) a + tm 𝓑 𝓐 (η (𝓑.d b)) a := by
    rw [← LinearMap.add_apply, ← map_add, hd, map_sub, LinearMap.sub_apply,
      Algebra.algebraMap_eq_smul_one, map_smul, map_smul, LinearMap.smul_apply]
  rw [h, e, tensor_Q_tm_incS s hs (hη _ _ hb), tensor_Q_tm_incS s hs hb, map_add, map_smul,
    map_units_smul, tensorMapLeft_tm, tensorMapLeft_tm, hi, Units.neg_smul, smul_add]
  abel

/-- A sum over the coproduct of `c` whose summand for `c' ⊗ c''` is the product of the counit of
`c''` and a value on `c'` has only one term, by the counit law. -/
private theorem ins_add_of_counit {V X : Type*} [AddCommGroup V] [Module k V]
    {𝒱 : ℤ → Submodule k V} [Decomposition 𝒱] [AddCommGroup X] [Module k X] {E g : X →ₗ[k] X}
    {Q : X →ₗ[k] GSym 𝒱 →ₗ[k] X} (h : ∀ x v, Q (E x) v + E (Q x v) = counit 𝒱 v • g x)
    (f : GSym 𝒱 →ₗ[k] X) (c : GSym 𝒱) : ins (E ∘ₗ f) Q c + E (ins f Q c) = g (f c) := by
  have h' : TensorProduct.lift (Q ∘ₗ E ∘ₗ f) + E ∘ₗ TensorProduct.lift (Q ∘ₗ f) =
      g ∘ₗ f ∘ₗ (TensorProduct.rid k _).toLinearMap ∘ₗ LinearMap.lTensor (GSym 𝒱) (counit 𝒱) :=
    TensorProduct.ext' fun u v ↦ by
      change Q (E (f u)) v + E (Q (f u) v) = g (f (counit 𝒱 v • u))
      rw [h, map_smul, map_smul]
  exact (LinearMap.congr_fun h' (comul c)).trans (congrArg (fun c ↦ g (f c)) (rid_comul c))

/-- The terms with the anchor in the differential of a family of cochains, as a sum over the
coproduct of a word of `𝓦`. -/
private theorem ins_tensor_Q_incS (ψ : GSym (𝓦.toGrModule.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐)
    (c : GSym 𝓦.gr) : ins ψ (s.tensor 𝓑 hs).Q (incS 𝓑 𝓦.toGrModule c) =
      ins (ψ ∘ₗ (incS 𝓑 𝓦.toGrModule).toLinearMap)
        ((s.tensor 𝓑 hs).Q.compl₂ (incS 𝓑 𝓦.toGrModule).toLinearMap) c :=
  (ins_map (tmk 𝓑 𝓦.toGrModule 1) (fun _ _ hx ↦ tmk_one_mem hx) .id .id (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) c).symm

/-- The homotopy formula on the words of `𝓦`, for a family `φ` of cochains of degree `n`. The terms
with brackets cancel, because the degrees of `φ` and of its image under the contraction differ by
one. The other terms are given by `tensor_Q_tensorMapLeft_add` and the counit law. -/
theorem ceD_contrFamily_add {ε : 𝓑.Point} (hη : IsHomog 𝓑.gr 𝓑.gr (-1) η)
    (hd : ∀ b, 𝓑.d (η b) + η (𝓑.d b) = b - algebraMap k B (ε.toAlgHom b)) {n : ℤ}
    (φ : cochains (𝓦.toGrModule.tensor 𝓑) n) (c : GSym 𝓦.gr) :
    (s.tensor 𝓑 hs).ceD (n - 1) (contrFamily 𝓦.toGrModule n hη φ) (incS 𝓑 𝓦.toGrModule c) +
      tensorMapLeft 𝓑 𝓐 η ((s.tensor 𝓑 hs).ceD n φ (incS 𝓑 𝓦.toGrModule c)) =
        (φ : GSym (𝓦.toGrModule.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐) (incS 𝓑 𝓦.toGrModule c) -
          tm 𝓑 𝓐 1 ((evalHom ε 𝓐).toAlgHom
            ((φ : GSym (𝓦.toGrModule.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐) (incS 𝓑 𝓦.toGrModule c))) := by
  obtain ⟨φ, hφ⟩ := φ
  have h : (contrFamily 𝓦.toGrModule n hη ⟨φ, hφ⟩ :
      GSym (𝓦.toGrModule.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐) ∘ₗ (incS 𝓑 𝓦.toGrModule).toLinearMap =
        tensorMapLeft 𝓑 𝓐 η ∘ₗ φ ∘ₗ (incS 𝓑 𝓦.toGrModule).toLinearMap :=
    LinearMap.ext (contrFamily_incS hη ⟨φ, hφ⟩)
  have key := ins_add_of_counit (E := tensorMapLeft 𝓑 𝓐 η)
    (Q := (s.tensor 𝓑 hs).Q.compl₂ (incS 𝓑 𝓦.toGrModule).toLinearMap)
    (g := (.id : TAlg 𝓑 𝓐 →ₗ[k] TAlg 𝓑 𝓐) - tm 𝓑 𝓐 1 ∘ₗ algHomLin (evalHom ε 𝓐).toAlgHom)
    (tensor_Q_tensorMapLeft_add s hs hη hd) (φ ∘ₗ (incS 𝓑 𝓦.toGrModule).toLinearMap) c
  rw [PreLInfAlgebroid.ceD_apply, PreLInfAlgebroid.ceD_apply,
    ParamExt.coder_incS (s.tensor_spec 𝓑 hs).2.1, contrFamily_incS, map_sub, map_units_smul,
    ins_tensor_Q_incS, ins_tensor_Q_incS, h, Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one,
    Units.neg_smul]
  refine .trans ?_ key
  abel

/-- **The homotopy formula for families of cochains.** Let `η` be a contraction of the parameters to
the point `ε`: the map `d η + η d` is the difference of the identity and the value at `ε`. Then the
application of `η` to the coefficients is a homotopy between the identity and the map which replaces
a family of cochains by the constant family with its value at `ε`. -/
theorem ceCdga_d_ceContr_add {ε : 𝓑.Point} (hη : IsHomog 𝓑.gr 𝓑.gr (-1) η)
    (hd : ∀ b, 𝓑.d (η b) + η (𝓑.d b) = b - algebraMap k B (ε.toAlgHom b))
    (x : CEAlg (𝓦.toGrModule.tensor 𝓑)) :
    (ceCdga (s.tensor 𝓑 hs)).d (ceContr 𝓦.toGrModule hη x) +
      ceContr 𝓦.toGrModule hη ((ceCdga (s.tensor 𝓑 hs)).d x) =
        x - (ceConst 𝓑 s hs).toAlgHom ((ceEval s hs ε).toAlgHom x) := by
  refine LinearMap.congr_fun (f := (ceCdga (s.tensor 𝓑 hs)).d ∘ₗ ceContr 𝓦.toGrModule hη +
    ceContr 𝓦.toGrModule hη ∘ₗ (ceCdga (s.tensor 𝓑 hs)).d)
    (g := .id - (ceConst 𝓑 s hs).toAlgHom.toLinearMap ∘ₗ (ceEval s hs ε).toAlgHom.toLinearMap)
    (CEAlg.hom_ext fun n φ ↦ ?_) x
  change (ceCdga (s.tensor 𝓑 hs)).d (ceContr 𝓦.toGrModule hη (CEAlg.ofCochain n φ)) +
    ceContr 𝓦.toGrModule hη ((ceCdga (s.tensor 𝓑 hs)).d (CEAlg.ofCochain n φ)) =
      CEAlg.ofCochain n φ - (ceConst 𝓑 s hs).toAlgHom
        ((ceEval s hs ε).toAlgHom (CEAlg.ofCochain n φ))
  rw [ceContr_ofCochain, ceCdga_d_ofCochain, ceCdga_d_ofCochain, ceContr_ofCochain,
    ceEval_ofCochain, ceConst_ofCochain, ← map_sub]
  refine (CEAlg.ofCochain_eq_add (sub_add_cancel n 1) (add_sub_cancel_right n 1) ?_).symm
  have h {m : ℤ} (e : m = n) {ψ : GSym (𝓦.toGrModule.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐}
      (hψ : ψ ∈ cochains (𝓦.toGrModule.tensor 𝓑) m) : ψ ∈ cochains (𝓦.toGrModule.tensor 𝓑) n :=
    e ▸ hψ
  have h₁ := h (sub_add_cancel n 1)
    ((s.tensor 𝓑 hs).ceD_mem_cochains (contrFamily 𝓦.toGrModule n hη φ).2)
  have h₂ := h (add_sub_cancel_right n 1) (contrFamily 𝓦.toGrModule (n + 1) hη
    ⟨(s.tensor 𝓑 hs).ceD n φ, (s.tensor 𝓑 hs).ceD_mem_cochains φ.2⟩).2
  refine isLin_tensor_ext
    (φ - constFamily 𝓑 𝓦.toGrModule n (evalFamily 𝓦.toGrModule n ε φ)).2.2
    (h₁.2.add h₂.2) fun c ↦ ?_
  rw [LinearMap.add_apply, contrFamily_incS, ceD_contrFamily_add s hs hη hd]
  exact congrArg (fun y : TAlg 𝓑 𝓐 ↦ (φ : GSym (𝓦.toGrModule.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐)
    (incS 𝓑 𝓦.toGrModule c) - y) (constFamily_incS (evalFamily 𝓦.toGrModule n ε φ) c)

end Identity

end Contraction

/-! ### The filtration by the degree of the words -/

/-- If all letters have negative degrees, then a word of degree `m ≥ 0` is a multiple of the empty
word. -/
theorem GSym.eq_counit_smul_one_of_mem_gr {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {𝒱 : ℤ → Submodule k V} (neg : ∀ i, 0 ≤ i → 𝒱 i = ⊥) {m : ℤ}
    (hm : 0 ≤ m) {c : GSym 𝒱} (hc : c ∈ GSym.gr 𝒱 m) : c = counit 𝒱 c • 1 := by
  induction hc using Submodule.span_induction with
  | zero => rw [map_zero, zero_smul]
  | add a b _ _ ha hb => rw [map_add, add_smul, ← ha, ← hb]
  | smul r a _ ha => rw [map_smul, smul_assoc, ← ha]
  | mem c h =>
    obtain ⟨l, hl, rfl⟩ := h
    rw [List.map_id'] at hm
    rcases eq_zero_or_sum_le_of_word neg hl with rfl | h
    · rw [map_zero, zero_smul]
    · cases hl with
      | one => rw [counit_one, one_smul]
      | cons => rw [List.length_cons] at h; lia

/-- If all letters have negative degrees, then there are no nonzero words of positive degree. -/
theorem GSym.eq_zero_of_mem_gr {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {𝒱 : ℤ → Submodule k V} (neg : ∀ i, 0 ≤ i → 𝒱 i = ⊥) {m : ℤ}
    (hm : 0 < m) {c : GSym 𝒱} (hc : c ∈ GSym.gr 𝒱 m) : c = 0 := by
  induction hc using Submodule.span_induction with
  | zero => rfl
  | add a b _ _ ha hb => rw [ha, hb, add_zero]
  | smul r a _ ha => rw [ha, smul_zero]
  | mem c h =>
    obtain ⟨l, hl, rfl⟩ := h
    rw [List.map_id'] at hm
    rcases eq_zero_or_sum_le_of_word neg hl with rfl | h
    · rfl
    · lia

section Filtration

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝓑 : Cdga k B} {𝓐 : Cdga k A} {W : Type*} [AddCommGroup W] [Module k W] [Module A W]
  [IsScalarTower k A W]

section

variable {𝓦 : GrModule 𝓐 W} {n : ℤ} {r r' : ℕ}

variable (𝓑 𝓦) in
/-- The filtration of the families of cochains by the degree of the words: `ceFil 𝓑 𝓦 r` consists of
the families which vanish on all words of `𝓦` of degree greater than `-r`. If `𝓐` is an algebra in
degree zero, then these are the families of cochains on `𝓦` of degree at least `r`, where the degree
of the coefficients is not counted. -/
def ceFil (r : ℕ) : Submodule k (CEAlg (𝓦.tensor 𝓑)) where
  carrier := {x | ∀ n m : ℤ, -r < m → ∀ c ∈ GSym.gr 𝓦.gr m,
    (CEAlg.component n x : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐) (incS 𝓑 𝓦 c) = 0}
  add_mem' h h' n m hm c hc := by
    rw [map_add, Submodule.coe_add, LinearMap.add_apply, h n m hm c hc, h' n m hm c hc, add_zero]
  zero_mem' n m _ c _ := by rw [map_zero]; rfl
  smul_mem' a _ h n m hm c hc := by
    rw [map_smul, Submodule.coe_smul, LinearMap.smul_apply, h n m hm c hc, smul_zero]

/-- A cochain on `𝓑 ⊗ 𝓦` of fixed degree belongs to the part `r` of the filtration if and only if it
vanishes on all words of `𝓦` of degree greater than `-r`. -/
theorem ofCochain_mem_ceFil {φ : cochains (𝓦.tensor 𝓑) n} :
    CEAlg.ofCochain n φ ∈ ceFil 𝓑 𝓦 r ↔ ∀ m : ℤ, -r < m → ∀ c ∈ GSym.gr 𝓦.gr m,
      (φ : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐) (incS 𝓑 𝓦 c) = 0 := by
  refine ⟨fun h m hm c hc ↦ by simpa using h n m hm c hc, fun h l m hm c hc ↦ ?_⟩
  obtain rfl | hl := eq_or_ne n l
  · rw [CEAlg.component_ofCochain, h m hm c hc]
  · rw [CEAlg.component_ofCochain_of_ne hl]; rfl

/-- The components of an element of the filtration belong to the filtration. -/
theorem ofCochain_component_mem_ceFil {x : CEAlg (𝓦.tensor 𝓑)} (hx : x ∈ ceFil 𝓑 𝓦 r) (n : ℤ) :
    CEAlg.ofCochain n (CEAlg.component n x) ∈ ceFil 𝓑 𝓦 r := ofCochain_mem_ceFil.2 (hx n)

/-- To show that a linear map preserves the filtration, it is enough to consider cochains of fixed
degree. -/
theorem map_mem_ceFil {T : CEAlg (𝓦.tensor 𝓑) →ₗ[k] CEAlg (𝓦.tensor 𝓑)}
    (h : ∀ n φ, CEAlg.ofCochain n φ ∈ ceFil 𝓑 𝓦 r → T (CEAlg.ofCochain n φ) ∈ ceFil 𝓑 𝓦 r')
    {x : CEAlg (𝓦.tensor 𝓑)} (hx : x ∈ ceFil 𝓑 𝓦 r) : T x ∈ ceFil 𝓑 𝓦 r' :=
  CEAlg.mem_of_component_mem (S := (ceFil 𝓑 𝓦 r').comap T) (x := x) fun n ↦
    h n _ (ofCochain_component_mem_ceFil hx n)

/-- If `𝓦` is zero in all degrees `i ≥ 0`, then the part `0` of the filtration contains
everything. -/
theorem ceFil_zero (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥) : ceFil 𝓑 𝓦 0 = ⊤ :=
  eq_top_iff.2 fun x _ n m hm c hc ↦ by
    rw [GSym.eq_zero_of_mem_gr neg (by simpa using hm) hc, map_zero, map_zero]

/-- The filtration is decreasing. -/
theorem ceFil_anti : Antitone (ceFil 𝓑 𝓦) := fun r r' h _ hx n m hm c hc ↦
  hx n m (by lia) c hc

/-- The product of elements of the parts `r` and `r'` of the filtration belongs to the part
`r + r'`. -/
theorem mul_mem_ceFil {x y : CEAlg (𝓦.tensor 𝓑)} (hx : x ∈ ceFil 𝓑 𝓦 r) (hy : y ∈ ceFil 𝓑 𝓦 r') :
    x * y ∈ ceFil 𝓑 𝓦 (r + r') := by
  refine map_mem_ceFil (T := LinearMap.mulRight k y) (fun n φ hφ ↦ ?_) hx
  refine map_mem_ceFil (T := LinearMap.mulLeft k (CEAlg.ofCochain n φ)) (fun m ψ hψ ↦ ?_) hy
  rw [ofCochain_mem_ceFil] at hφ hψ
  rw [LinearMap.mulLeft_apply, CEAlg.ofCochain_mul_ofCochain, ofCochain_mem_ceFil]
  intro l hl c hc
  let f : GSym 𝓦.gr →ₗ[k] TAlg 𝓑 𝓐 := φ.1 ∘ₗ (incS 𝓑 𝓦).toLinearMap
  let g : GSym 𝓦.gr →ₗ[k] TAlg 𝓑 𝓐 := ψ.1 ∘ₗ (incS 𝓑 𝓦).toLinearMap
  have h := cup_map (κ := .id) (p := tmk 𝓑 𝓦 1) (φ := f) (ψ := g) (φ' := φ.1) (ψ' := ψ.1)
    (fun _ _ hx ↦ tmk_one_mem hx) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) m c
  exact h.symm.trans (cup_eq_zero_of_mem_gr hφ hψ m (by push_cast at hl; lia) hc)

/-- An operator on the coefficients preserves the filtration. -/
theorem ceContr_mem_ceFil {η : B →ₗ[k] B} (hη : IsHomog 𝓑.gr 𝓑.gr (-1) η)
    {x : CEAlg (𝓦.tensor 𝓑)} (hx : x ∈ ceFil 𝓑 𝓦 r) : ceContr 𝓦 hη x ∈ ceFil 𝓑 𝓦 r :=
  map_mem_ceFil (fun n φ hφ ↦ by
    rw [ofCochain_mem_ceFil] at hφ
    rw [ceContr_ofCochain, ofCochain_mem_ceFil]
    intro m hm c hc
    rw [contrFamily_incS, hφ m hm c hc, map_zero]) hx

/-- If `𝓑` and `𝓐` have no elements of negative degree, then the elements of degree `n < r` in the
part `r` of the filtration vanish. -/
theorem eq_zero_of_ofCochain_mem_ceFil (h𝓑 : 𝓑.IsNonneg) (h𝓐 : 𝓐.IsNonneg) (hn : n < r)
    {φ : cochains (𝓦.tensor 𝓑) n} (hφ : CEAlg.ofCochain n φ ∈ ceFil 𝓑 𝓦 r) : φ = 0 := by
  rw [ofCochain_mem_ceFil] at hφ
  refine Subtype.ext (isLin_tensor_ext φ.2.2 .zero fun c ↦ ?_)
  refine LinearMap.congr_fun
    (f := (φ : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐) ∘ₗ (incS 𝓑 𝓦).toLinearMap) (g := 0)
    (hom_ext_of_mem (𝒲 := GSym.gr 𝓦.gr) fun m c hc ↦ ?_) c
  rcases lt_or_ge (-r : ℤ) m with hm | hm
  · exact hφ m hm c hc
  · have h := (comp_incS_mem_paramCochains φ.2).1 m c hc
    rwa [h𝓑.tensor h𝓐 _ (by lia), Submodule.mem_bot] at h

end

section

variable {𝓦 : DGModule 𝓐 W} (s : LInfAlgebroid 𝓦.toGrModule) (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)
  {r : ℕ}

/-- If `𝓐` has no elements of positive degree, then the constant families of cochains of positive
degree belong to the part `1` of the filtration. -/
theorem ceConst_mem_ceFil_one (h𝓐 : ∀ i, 0 < i → 𝓐.gr i = ⊥) {n : ℤ} (hn : 0 < n)
    (φ : cochains 𝓦.toGrModule n) :
    (ceConst 𝓑 s hs).toAlgHom (CEAlg.ofCochain n φ) ∈ ceFil 𝓑 𝓦.toGrModule 1 := by
  rw [ceConst_ofCochain, ofCochain_mem_ceFil]
  intro m hm c hc
  have h := φ.2.1 m c hc
  rw [h𝓐 _ (by push_cast at hm; lia), Submodule.mem_bot] at h
  rw [constFamily_incS, h, map_zero]

end

end Filtration

/-! ### Functions -/

section Functions

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝓐 : Cdga k A} {A₀ : Type*} [CommRing A₀] [Algebra k A₀]

/-- The functions in `𝓐` as functions in `𝓑 ⊗ 𝓐`: the function `a` is `1 ⊗ a`. -/
noncomputable def Cdga.Functions.tensor (𝓑 : Cdga k B) (f₀ : 𝓐.Functions A₀) :
    (𝓑.tensor 𝓐).Functions A₀ where
  toAlgHom := (inclA 𝓑 𝓐).toAlgHom.comp f₀.toAlgHom
  map_mem a := (inclA 𝓑 𝓐).map_mem (f₀.map_mem a)

/-- The function `a` in `𝓑 ⊗ 𝓐` is `1 ⊗ a`. -/
theorem Cdga.Functions.tensor_apply (𝓑 : Cdga k B) (f₀ : 𝓐.Functions A₀) (a : A₀) :
    (f₀.tensor 𝓑).toAlgHom a = tm 𝓑 𝓐 1 (f₀.toAlgHom a) := rfl

variable {𝓑 : Cdga k B} {W : Type*} [AddCommGroup W] [Module k W] [Module A W]
  [IsScalarTower k A W] {𝓦 : DGModule 𝓐 W} (s : LInfAlgebroid 𝓦.toGrModule)
  (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)

/-- The constant family of a function is this function in `𝓑 ⊗ 𝓐`. -/
theorem ceConst_isOver (f₀ : 𝓐.Functions A₀) :
    (ceConst 𝓑 s hs).IsOver (f₀.toCE s) ((f₀.tensor 𝓑).toCE (s.tensor 𝓑 hs)) := fun a ↦ by
  rw [Cdga.Functions.toCE_apply, Cdga.Functions.toCE_apply, ceConst_ofCochain]
  refine congrArg _ (Subtype.ext (eq_constFamily 𝓑
    (constCochain_mem_cochains ((f₀.tensor 𝓑).map_mem a)) fun c ↦ ?_))
  rw [constCochain_apply, constCochain_apply, map_smul, incS, counit_map]
  rfl

variable {η : B →ₗ[k] B} (hη : IsHomog 𝓑.gr 𝓑.gr (-1) η)

/-- An operator on the coefficients is linear over the functions. -/
theorem ceContr_functions_mul (f₀ : 𝓐.Functions A₀) (a : A₀)
    (x : CEAlg (𝓦.toGrModule.tensor 𝓑)) : ceContr 𝓦.toGrModule hη
      (((f₀.tensor 𝓑).toCE (s.tensor 𝓑 hs)).toAlgHom a * x) =
        ((f₀.tensor 𝓑).toCE (s.tensor 𝓑 hs)).toAlgHom a * ceContr 𝓦.toGrModule hη x := by
  refine LinearMap.congr_fun (f := ceContr 𝓦.toGrModule hη ∘ₗ
    LinearMap.mulLeft k (((f₀.tensor 𝓑).toCE (s.tensor 𝓑 hs)).toAlgHom a))
    (g := LinearMap.mulLeft k (((f₀.tensor 𝓑).toCE (s.tensor 𝓑 hs)).toAlgHom a) ∘ₗ
      ceContr 𝓦.toGrModule hη) (CEAlg.hom_ext fun n φ ↦ ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
    Cdga.Functions.toCE_mul_ofCochain, ceContr_ofCochain, ceContr_ofCochain,
    Cdga.Functions.toCE_mul_ofCochain]
  have h := smul_mem_cochains_of_mem_gr_zero ((f₀.tensor 𝓑).map_mem a)
    (contrFamily 𝓦.toGrModule n hη φ).2
  refine congrArg _ (Subtype.ext (isLin_tensor_ext (contrFamily 𝓦.toGrModule n hη _).2.2 h.2
    fun c ↦ ?_))
  rw [contrFamily_incS]
  refine (tensorMapLeft_one_tm_mul hη (f₀.map_mem a) _).trans ?_
  rw [mul_zero, Int.negOnePow_zero, one_smul, LinearMap.smul_apply, contrFamily_incS]
  rfl

/-- If the values of `η` vanish at the point `ε`, then so do the families of cochains with
coefficients in the image of `η`. -/
theorem ceEval_ceContr {ε : 𝓑.Point} (h : ∀ b, ε.toAlgHom (η b) = 0)
    (x : CEAlg (𝓦.toGrModule.tensor 𝓑)) :
    (ceEval s hs ε).toAlgHom (ceContr 𝓦.toGrModule hη x) = 0 := by
  refine LinearMap.congr_fun (f := (ceEval s hs ε).toAlgHom.toLinearMap ∘ₗ
    ceContr 𝓦.toGrModule hη) (g := 0) (CEAlg.hom_ext fun n φ ↦ ?_) x
  rw [LinearMap.comp_apply, ceContr_ofCochain, AlgHom.toLinearMap_apply, ceEval_ofCochain]
  refine (congrArg _ (Subtype.ext (LinearMap.ext fun c ↦ ?_))).trans (map_zero _)
  rw [evalFamily_apply, contrFamily_incS, evalHom_tensorMapLeft h]
  rfl

/-- An operator of degree `-1` on the coefficients has degree `-1` on the families of cochains. -/
theorem ceContr_mem_gr {n : ℤ} {x : CEAlg (𝓦.toGrModule.tensor 𝓑)}
    (hx : x ∈ (ceCdga (s.tensor 𝓑 hs)).gr n) :
    ceContr 𝓦.toGrModule hη x ∈ (ceCdga (s.tensor 𝓑 hs)).gr (n - 1) := by
  obtain ⟨φ, rfl⟩ := hx
  exact ⟨_, (ceContr_ofCochain hη φ).symm⟩

end Functions

/-! ### Pull-backs over the parameters -/

section PullBack

variable {k A B : Type*} [CommRing k] [Algebra ℚ k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝓐 : Cdga k A} {𝓑 : Cdga k B} {W W' : Type*} [AddCommGroup W] [Module k W] [Module A W]
  [IsScalarTower k A W] [AddCommGroup W'] [Module k W'] [Module A W'] [IsScalarTower k A W']
  {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'} {s : LInfAlgebroid 𝓦.toGrModule}
  {hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x} {s' : LInfAlgebroid 𝓦'.toGrModule}
  {hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x}

/-- The value at a point of the map of coalgebras of an `L∞`-morphism over `𝓑` is the map of
coalgebras of its value. -/
theorem LInfHom.evalS_expo (ε : 𝓑.Point)
    (K : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid)
    (z : GSym (𝓦.toGrModule.tensor 𝓑).gr) : evalS ε 𝓦'.toGrModule (expo K.F z) =
      expo (K.eval ε).F (evalS ε 𝓦.toGrModule z) := by
  rw [evalS, evalS, map_expo K.isHomog_F K.F_one, expo_map]
  exact congrArg (fun G ↦ expo G z) (LinearMap.ext fun z ↦ (LInfHom.eval_spec ε K z).symm)

/-- **The value of a pull-back over the parameters.** The values at a point commute with the
pull-back of cochains along an `L∞`-morphism over `𝓑`. -/
theorem ceEval_cePull (ε : 𝓑.Point)
    (K : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid)
    (x : CEAlg (𝓦'.toGrModule.tensor 𝓑)) : (ceEval s hs ε).toAlgHom ((cePull K).toAlgHom x) =
      (cePull (K.eval ε)).toAlgHom ((ceEval s' hs' ε).toAlgHom x) := by
  refine LinearMap.congr_fun (f := (ceEval s hs ε).toAlgHom.toLinearMap ∘ₗ
    (cePull K).toAlgHom.toLinearMap) (g := (cePull (K.eval ε)).toAlgHom.toLinearMap ∘ₗ
      (ceEval s' hs' ε).toAlgHom.toLinearMap) (CEAlg.hom_ext fun n φ ↦ ?_) x
  change (ceEval s hs ε).toAlgHom ((cePull K).toAlgHom (CEAlg.ofCochain n φ)) =
    (cePull (K.eval ε)).toAlgHom ((ceEval s' hs' ε).toAlgHom (CEAlg.ofCochain n φ))
  rw [cePull_ofCochain, ceEval_ofCochain, ceEval_ofCochain, cePull_ofCochain]
  refine congrArg _ (Subtype.ext (LinearMap.ext fun c ↦ ?_))
  refine (evalFamily_evalS ε φ (expo K.F (incS 𝓑 𝓦.toGrModule c))).trans ?_
  rw [LInfHom.evalS_expo, evalS_incS]
  rfl

end PullBack

/-! ### The family of pull-backs along an `L∞`-morphism with parameters -/

section Family

variable {k A B M V : Type*} [CommRing k] [Algebra ℚ k] [Ring A] [Algebra k A] [Ring B]
  [Algebra k B] {𝓐 : Cdga k A} {𝓑 : Cdga k B} [AddCommGroup M] [Module k M] [Module A M]
  [IsScalarTower k A M] [AddCommGroup V] [Module k V] [Module (TAlg 𝓑 𝓐) V] {𝓜 : DGModule 𝓐 M}
  {𝓥 : GrModule (𝓑.tensor 𝓐) V} {t : LInfAlgebroid 𝓜.toGrModule}
  {ht : ∀ x, t.q (ι 𝓜.gr x) = 𝓜.d x} {r : LInfAlgebroid 𝓥} {n : ℤ}

/-- **The family of pull-backs along an `L∞`-morphism with parameters.** Let `K` be an
`L∞`-morphism over `𝓑 ⊗ 𝓐` from `r` to the scalar extension `𝓑 ⊗ t`. It gives a homomorphism of dg
algebras from the cochains on `t` to the cochains on `r`: the pull-back along `K` of the constant
families of cochains on `t`. If `r` is the scalar extension of an `L∞`-algebroid `s` over `𝓐`, then
this is a family of homomorphisms from the cochains on `t` to the cochains on `s` with the
parameters `𝓑`. -/
noncomputable def ceFamily
    (K : LInfHom r.toPreLInfAlgebroid (t.tensor 𝓑 ht).toPreLInfAlgebroid) :
    CdgaHom (ceCdga t) (ceCdga r) :=
  (cePull K).comp (ceConst 𝓑 t ht)

section

variable (K : LInfHom r.toPreLInfAlgebroid (t.tensor 𝓑 ht).toPreLInfAlgebroid)

/-- The family of pull-backs sends a cochain `φ` to the composition of its constant family with the
map of coalgebras of `K`. -/
theorem ceFamily_ofCochain (φ : cochains 𝓜.toGrModule n) :
    (ceFamily K).toAlgHom (CEAlg.ofCochain n φ) =
      CEAlg.ofCochain n ⟨(constFamily 𝓑 𝓜.toGrModule n φ :
        GSym (𝓜.toGrModule.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐) ∘ₗ expo K.F,
          K.comp_expo_mem_cochains (Subtype.property _)⟩ :=
  (congrArg (cePull K).toAlgHom (ceConst_ofCochain t ht φ)).trans (cePull_ofCochain K _)

/-- **The family of pull-backs is the identity on functions**: it sends each function to its
constant family. -/
theorem ceFamily_isOver {A₀ : Type*} [CommRing A₀] [Algebra k A₀] (f₀ : 𝓐.Functions A₀) :
    (ceFamily K).IsOver (f₀.toCE t) ((f₀.tensor 𝓑).toCE r) := fun a ↦
  (congrArg (cePull K).toAlgHom (ceConst_isOver t ht f₀ a)).trans
    (cePull_isOver_toCE (f₀.tensor 𝓑) K a)

end

/-- The value of the family of pull-backs at a point `ε` of the parameters is the pull-back along
the value of the `L∞`-morphism at `ε`. -/
theorem ceEval_comp_ceFamily {W : Type*} [AddCommGroup W] [Module k W] [Module A W]
    [IsScalarTower k A W] {𝓦 : DGModule 𝓐 W} {s : LInfAlgebroid 𝓦.toGrModule}
    {hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x} (ε : 𝓑.Point)
    (K : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (t.tensor 𝓑 ht).toPreLInfAlgebroid) :
    (ceEval s hs ε).comp (ceFamily K) = cePull (K.eval ε) :=
  CdgaHom.ext fun x ↦ (ceEval_cePull ε K _).trans
    (congrArg (cePull (K.eval ε)).toAlgHom (ceEval_ceConst t ht ε x))

end Family

/-! ### The cylinder of cochains over the interval -/

universe u

namespace LInfAlgebroidCat

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
  {X Y : LInfAlgebroidCat (Cdga.ofComm k A)}

/-- **The cylinder of cochains over the interval.** Let `X` be an `L∞`-algebroid in negative degrees
over a commutative algebra `A`, and let `Ω` be the algebra of polynomial forms on the interval. The
cochains on `Ω ⊗ X` form a cylinder on the Chevalley–Eilenberg algebra of `X`. Its elements are the
families of cochains on `X` over the interval, with the polynomial forms on the interval as
coefficients.

* The functions are the functions of `A`, which do not depend on the coordinate of the interval.
* `ev i` is the value of a family at the end point `i`, and `const` gives the constant families.
* `contr i` integrates the coefficients from the end point `i`.
* The part `r` of the filtration consists of the families of cochains of degree at least `r`: they
  vanish on the words of `X` of degree greater than `-r`. The degree of the coefficients is not
  counted. -/
noncomputable def ceCylinder (hX : X.IsConnective) :
    Cdga.Cylinder (ceFunctions X.str) (ceCdga (X.str.tensor (formCdga k 1) X.str_ι)) where
  functions := ((Cdga.Functions.ofComm k A).tensor (formCdga k 1)).toCE _
  ev i := ceEval X.str X.str_ι (formVertex k 1 i)
  const := ceConst (formCdga k 1) X.str X.str_ι
  contr i := ceContr X.dg.toGrModule (isHomog_vertexHomotopy k 1 i)
  fil := ceFil (formCdga k 1) X.dg.toGrModule
  const_isOver := ceConst_isOver _ _ _
  ev_const _ := ceEval_ceConst _ _ _
  contr_mem i _ _ := ceContr_mem_gr X.str X.str_ι (isHomog_vertexHomotopy k 1 i)
  contr_functions_mul i := ceContr_functions_mul X.str X.str_ι (isHomog_vertexHomotopy k 1 i) _
  ev_contr i := ceEval_ceContr X.str X.str_ι (isHomog_vertexHomotopy k 1 i)
    (formVertex_vertexHomotopy k 1 i)
  d_contr_add i := ceCdga_d_ceContr_add X.str X.str_ι (isHomog_vertexHomotopy k 1 i)
    (vertexHomotopy_d_add k 1 i)
  fil_zero := ceFil_zero hX
  fil_anti := ceFil_anti
  decompose_mem_fil _ c hc n := by
    rw [coe_decompose_ceCdga]
    exact ofCochain_component_mem_ceFil hc n
  mul_mem_fil := mul_mem_ceFil
  contr_mem_fil i _ _ := ceContr_mem_ceFil (isHomog_vertexHomotopy k 1 i)
  const_mem_fil n hn b hb := by
    obtain ⟨φ, rfl⟩ := hb
    exact ceConst_mem_ceFil_one X.str X.str_ι (fun i hi ↦ (Submodule.eq_bot_iff _).2 fun a ha ↦
      (Cdga.mem_ofComm_gr.1 ha).resolve_left hi.ne') hn φ
  eq_zero_of_mem_fil r n hn c hc hc' := by
    obtain ⟨φ, rfl⟩ := hc'
    rw [eq_zero_of_ofCochain_mem_ceFil (formCdga_isNonneg k 1)
      (Cdga.isFormAlgebra_ofComm k A).isNonneg hn hc, map_zero]

/-- **The family of pull-backs over the interval is pointed.** Let `K` be an edge of the mapping
space, that is, an `L∞`-morphism over the polynomial forms on the interval. A cochain on `Y` of
positive degree vanishes on the empty word, and the map of coalgebras of `K` preserves the empty
word. So the image of the cochain under `ceFamily K` vanishes on the words of `X` of degree zero. -/
theorem isPointed_ceFamily (hX : X.IsConnective)
    (K : LInfHom (X.str.tensor (formCdga k 1) X.str_ι).toPreLInfAlgebroid
      (Y.str.tensor (formCdga k 1) Y.str_ι).toPreLInfAlgebroid) :
    (ceCylinder hX).IsPointed (ceFunctions Y.str) (ceFamily K) where
  isOver := ceFamily_isOver K _
  map_mem_fil n hn b hb := by
    obtain ⟨φ, rfl⟩ := hb
    change (ceFamily K).toAlgHom (CEAlg.ofCochain n φ) ∈ ceFil (formCdga k 1) X.dg.toGrModule 1
    rw [ceFamily_ofCochain, ofCochain_mem_ceFil]
    intro m hm c hc
    have h : (φ : GSym Y.dg.gr →ₗ[k] A) 1 = 0 :=
      (Cdga.mem_ofComm_gr.1 (φ.2.1 0 1 (one_mem_wt _))).resolve_left (by lia)
    rw [GSym.eq_counit_smul_one_of_mem_gr hX (by push_cast at hm; lia) hc, map_smul, map_smul,
      LinearMap.comp_apply, map_one, expo_one K.F_one, ← map_one (incS (formCdga k 1) _),
      constFamily_incS, h, map_zero, smul_zero]

/-- **Pointed polynomial cylinders.** Let `X` be an `L∞`-algebroid in negative degrees. Two
homomorphisms `φ` and `ψ` from the Chevalley–Eilenberg algebra of `Y` to the Chevalley–Eilenberg
algebra of `X` are joined by a pointed polynomial cylinder if there is a homomorphism `H` from the
Chevalley–Eilenberg algebra of `Y` to the cylinder `HolFol.LInfAlgebroidCat.ceCylinder` of the
families of cochains on `X` with polynomial coefficients which is pointed and has the values `φ` and
`ψ` at the end points of the interval. The homomorphism `H` is pointed if it is the identity on the
functions of `A` and if the images of the cochains of positive degree vanish on the empty word.

If `X` is finitely generated in each degree, then these families of cochains are the elements of the
tensor product of the polynomial forms on the interval and the Chevalley–Eilenberg algebra of `X`,
and this relation is `HolFol.LInfAlgebroidCat.JoinedByCylinder`
(`HolFol.LInfAlgebroidCat.joinedByCylinder_iff_pointedPolynomialHomotopic`). -/
def PointedPolynomialHomotopic (hX : X.IsConnective)
    (φ ψ : CdgaHom (ceCdga Y.str) (ceCdga X.str)) : Prop :=
  ∃ H, (ceCylinder hX).IsPointed (ceFunctions Y.str) H ∧
    ((ceCylinder hX).ev 0).comp H = φ ∧ ((ceCylinder hX).ev 1).comp H = ψ

/-- A pointed polynomial cylinder is a pointed homotopy. -/
theorem PointedPolynomialHomotopic.pointedHomotopic {hX : X.IsConnective}
    {φ ψ : CdgaHom (ceCdga Y.str) (ceCdga X.str)} (h : PointedPolynomialHomotopic hX φ ψ) :
    CdgaHom.PointedHomotopic.{u} (ceFunctions Y.str) (ceFunctions X.str) φ ψ :=
  let ⟨H, hH, h₀, h₁⟩ := h
  ⟨_, _, _, _, ceCylinder hX, H, hH, h₀, h₁⟩

/-- **Homotopic morphisms have homotopic pull-backs.** Let `X` be an `L∞`-algebroid in negative
degrees. If there is an edge from `F` to `G` in the mapping space from `X` to `Y`, then the
pull-backs of cochains along `F` and `G` are joined by a pointed polynomial cylinder. -/
theorem pointedPolynomialHomotopic_cePull (hX : X.IsConnective) {F G : X ⟶ Y}
    (h : Nonempty (SSet.Edge (homEquiv' X Y F) (homEquiv' X Y G))) :
    PointedPolynomialHomotopic hX (cePull F) (cePull G) := by
  obtain ⟨K, rfl, rfl⟩ := nonempty_edge_iff.1 h
  exact ⟨ceFamily K, isPointed_ceFamily hX K, ceEval_comp_ceFamily _ K, ceEval_comp_ceFamily _ K⟩

/-- Let `X` be an `L∞`-algebroid in negative degrees. If there is an edge from `F` to `G` in the
mapping space from `X` to `Y`, then there is a pointed homotopy between the pull-backs of cochains
along `F` and `G`. The cylinder of this homotopy is `HolFol.LInfAlgebroidCat.ceCylinder`. -/
theorem pointedHomotopic_cePull (hX : X.IsConnective) {F G : X ⟶ Y}
    (h : Nonempty (SSet.Edge (homEquiv' X Y F) (homEquiv' X Y G))) :
    CdgaHom.PointedHomotopic.{u} (ceFunctions Y.str) (ceFunctions X.str) (cePull F) (cePull G) :=
  (pointedPolynomialHomotopic_cePull hX h).pointedHomotopic

end LInfAlgebroidCat

end HolFol
