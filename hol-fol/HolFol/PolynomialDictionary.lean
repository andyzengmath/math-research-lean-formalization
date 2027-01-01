module

public import HolFol.CochainFamilies

/-!
# The polynomial dictionary

Let `k` be a commutative ring which contains the rational numbers, let `A` be a commutative algebra
over `k`, and let `s` and `t` be `L∞`-algebroids on dg modules `𝓦` and `𝓜` over `A`. Let `𝓑` be a
commutative dg algebra over `k`, whose elements we consider as parameters. The main example is the
algebra of polynomial forms on a simplex. An `L∞`-morphism from `s` to `t` with the parameters `𝓑`
is an `L∞`-morphism `K` over `𝓑 ⊗ A` from `𝓑 ⊗ s` to `𝓑 ⊗ t`. The pull-backs of cochains along `K`
form a family `HolFol.ceFamily K` of homomorphisms from the Chevalley–Eilenberg algebra of `t` to
the Chevalley–Eilenberg algebra of `s`. This is a homomorphism of dg algebras from the cochains on
`t` to the cochains on `𝓑 ⊗ s`. It is the identity on functions, and it is pointed
(`HolFol.IsPointedFamily`). Here we show that all such families arise in this way, each from exactly
one `L∞`-morphism with the parameters `𝓑`, under the following hypotheses.

* The module `𝓜` is projective, zero in all degrees `i ≥ 0`, and finitely generated in each degree.
* The degrees of the elements of `𝓑` lie between `0` and a number `N`.

There is no hypothesis on `𝓦`, and the degrees of `𝓜` can be unbounded below. This is the reduced
polynomial dictionary in the paper on global `L∞`-algebroid resolutions. In the paper the families
have values in a tensor product and not in the cochains on `𝓑 ⊗ s`. The two algebras are compared in
`HolFol.CochainTensor`; see the last section below.

* `HolFol.ceFamily_injective`: an `L∞`-morphism with parameters is determined by its family of
  pull-backs.
* `HolFol.exists_ceFamily_eq`: a pointed family of homomorphisms which is the identity on functions
  is the family of pull-backs along an `L∞`-morphism with parameters.
* `HolFol.ceFamilyEquiv`: **the dictionary with parameters**, the bijection `K ↦ ceFamily K`.

**Mapping spaces.** Let `k` be a field of characteristic zero. The `n`-simplices of the mapping
space `HolFol.mapSSet` from `s` to `t` are the `L∞`-morphisms with the polynomial forms on the
`n`-simplex as parameters.

* `HolFol.polyFamilySSet`: the simplicial set whose `n`-simplices are the pointed families of
  homomorphisms which are the identity on functions, with the polynomial forms on the `n`-simplex as
  parameters. The faces and the degeneracies pull back the coefficients.
* `HolFol.mapSSetIso`: the dictionary is an isomorphism of simplicial sets from the mapping space to
  this simplicial set.
* `HolFol.LInfAlgebroidCat.existsUnique_ceFamily_eq` and `HolFol.LInfAlgebroidCat.mapSSetIso` state
  the results for objects `X` and `Y` of the category of `L∞`-algebroids over `A`.
* `HolFol.LInfAlgebroidCat.mapPolyIso`: let `X` lie in negative degrees, and let `Y` satisfy the
  hypotheses above. Then the simplicial set of pointed families is also isomorphic to the simplicial
  set `HolFol.LInfAlgebroidCat.mapPoly`, whose `n`-simplices are the morphisms over `A` from `X` to
  the connective cover of the extension of `Y` with constant anchor to the polynomial forms on the
  `n`-simplex. The isomorphism sends a morphism to the pull-back of cochains along this morphism
  (`HolFol.LInfAlgebroidCat.onCochains_mapPolyIso`).
* `HolFol.LInfAlgebroidCat.nonempty_edge_iff_exists_family`: there is an edge from `F` to `G` in the
  mapping space if and only if there is a pointed family of homomorphisms over the interval which is
  the identity on functions and has the values `cePull F` and `cePull G` at the end points. If `X`
  lies in negative degrees, then such a family is the same as a pointed homotopy with values in the
  cylinder of cochains (`HolFol.LInfAlgebroidCat.isPointed_ceCylinder_iff`,
  `HolFol.LInfAlgebroidCat.nonempty_edge_iff_pointedPolynomialHomotopic`). So for `L∞`-algebroids on
  projective modules which are finitely generated in each degree, the homotopies in
  `HolFol.LInfAlgebroidCat.WeaklyEquivalent.exists_homotopyEquiv` are the pointed polynomial
  cylinders of the paper; see `HolFol.PointedCylinders`.

**The proof.** Let `H` be a pointed family of homomorphisms which is the identity on functions. A
linear functional `ξ` on `𝓜` gives the cochain `ξ ∘ letter` on `t`, and `H` sends it to a family of
cochains on `s`. This family depends `A`-linearly on `ξ`. On the other hand, `ξ` has an extension
`1 ⊗ ξ` from `𝓑 ⊗ 𝓜` to `𝓑 ⊗ A` (`HolFol.extFunctional`), and these extensions separate the points
of `𝓑 ⊗ 𝓜`. So finite projective duality gives a multilinear map `F` from the words of `𝓑 ⊗ 𝓦` to
`𝓑 ⊗ 𝓜` with `(1 ⊗ ξ) (F c) = H (ξ ∘ letter) c` for all `ξ` (`HolFol.exists_taylor_tensor`). Let `c`
have the degree `i`, and let `e_j`, `e^j` be finite dual bases of the parts of `𝓜` of the degrees
`i - N, …, i`. Then `F c = ∑ j, ± H (e^j ∘ letter) c • (1 ⊗ e_j)`. This sum is finite because `𝓑`
is bounded.

Because `H` is pointed, `F` vanishes on the empty word. So we can pull back cochains along `F`. The
pull-back of the constant families of cochains on `t` agrees with `H` on functions and on linear
functionals. These generate the Chevalley–Eilenberg algebra of `t`, so the two homomorphisms are
equal. Because `H` commutes with the differentials of functions and of linear functionals, `F` is
compatible with the anchors of the elements of `A` and with the brackets. The anchor of an element
`b` of `𝓑` is zero on the nonempty words, and its value on the empty word is `d b`, both for `𝓑 ⊗ s`
and for `𝓑 ⊗ t`. So `F` is compatible with the anchors of all elements of `𝓑 ⊗ A`, and it consists
of the Taylor coefficients of an `L∞`-morphism.

**Families and tensor products.** In the paper the families of cochains on `s` are the elements of
the tensor product of the Chevalley–Eilenberg algebra of `s` with `𝓑`. Here they are the cochains on
`𝓑 ⊗ s`, that is, all cochains on `s` with values in `𝓑 ⊗ A`. The homomorphism of dg algebras
`HolFol.ceTensor` from the tensor product to the cochains on `𝓑 ⊗ s` sends `b ⊗ φ` to the family
with the values `b ⊗ φ c`. Let `𝓑` be a projective module over `k`, for example because `k` is a
field. If `𝓦` is zero in all degrees `i ≥ 0` and finitely generated in each degree, and if `𝓑` has
no elements of negative degree, then `HolFol.ceTensor` is bijective (`HolFol.ceTensor_bijective`),
and the dictionary is the one of the paper (`HolFol.ceFamilyEquivTensor` and
`HolFol.LInfAlgebroidCat.mapPolyIsoTensor`).
-/

@[expose] public section

universe u w

namespace HolFol

open DirectSum GSym TensorProduct CEAlg

/-! ### Extensions of linear functionals to the parameters -/

section Extensions

/-- A graded projective module over a commutative algebra in degree zero has a dual basis with
homogeneous generators. -/
theorem nonempty_dualBasis_of_projective {k A : Type*} {M : Type w} [CommRing k] [CommRing A]
    [Algebra k A] [AddCommGroup M] [Module k M] [Module A M] (𝓜 : GrModule (Cdga.ofComm k A) M)
    [Module.Projective A M] : Nonempty (DualBasis.{_, _, _, w} 𝓜) := by
  obtain ⟨σ, hσ, hσe⟩ := exists_homogeneous_coord 𝓜.baseGr (projective_gr_of_projective 𝓜.baseGr)
  exact ⟨{
    I := Σ j, 𝓜.baseGr j
    e := fun i ↦ i.2
    deg := fun i ↦ i.1
    coord := σ
    e_mem := fun i ↦ i.2.2
    coord_mem := fun {m x} hx i ↦ Cdga.mem_ofComm_gr.2 <| by
      rcases eq_or_ne i.1 m with rfl | hi
      exacts [.inl (sub_self _), .inr (hσ m x hx i hi)]
    sum_coord := hσe }⟩

variable {k A B M : Type*} [CommRing k] [CommRing A] [Algebra k A] [Ring B] [Algebra k B]
  {𝓑 : Cdga k B} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  {𝓜 : GrModule (Cdga.ofComm k A) M}

variable (𝓑) in
/-- The extension `1 ⊗ ξ` of a linear functional `ξ` of degree `n` on `𝓜` to `𝓑 ⊗ 𝓜`. It sends
`b ⊗ x` to `b ⊗ ξ x`, up to the sign `(-1) ^ (n * i)` if `b` has the degree `i`. We define it as the
restriction to the letters of the constant family of the cochain which is given by `ξ`. -/
noncomputable def extFunctional (n : ℤ) (ξ : linearFunctionals 𝓜 n) :
    TMod 𝓑 𝓜 →ₗ[k] TAlg 𝓑 (Cdga.ofComm k A) :=
  (constFamily 𝓑 𝓜 n (linearCochain 𝓜 n ξ) :
    GSym (𝓜.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 (Cdga.ofComm k A)) ∘ₗ ι (𝓜.tensor 𝓑).gr

/-- The extension of a linear functional is linear over `𝓑 ⊗ A`, up to the usual sign. -/
theorem extFunctional_smul (n : ℤ) (ξ : linearFunctionals 𝓜 n) (i : ℤ)
    (a : TAlg 𝓑 (Cdga.ofComm k A)) (ha : a ∈ (𝓑.tensor (Cdga.ofComm k A)).gr i) (y : TMod 𝓑 𝓜) :
    extFunctional 𝓑 n ξ (a • y) = (n * i).negOnePow • a • extFunctional 𝓑 n ξ y := by
  have h := (constFamily 𝓑 𝓜 n (linearCochain 𝓜 n ξ)).2.2 ha y 1
  rwa [mul_one, mul_one] at h

theorem extFunctional_one_tmk (n : ℤ) (ξ : linearFunctionals 𝓜 n) (x : M) :
    extFunctional 𝓑 n ξ (tmk 𝓑 𝓜 1 x) = tm 𝓑 (Cdga.ofComm k A) 1 ((ξ : M →ₗ[A] A) x) := by
  have h := constFamily_incS (𝓑 := 𝓑) (linearCochain 𝓜 n ξ) (ι 𝓜.gr x)
  rw [ParamExt.incS_ι, linearCochain_apply, letter_ι] at h
  exact h

theorem extFunctional_tmk (n : ℤ) (ξ : linearFunctionals 𝓜 n) {i : ℤ} {b : B} (hb : b ∈ 𝓑.gr i)
    (x : M) : extFunctional 𝓑 n ξ (tmk 𝓑 𝓜 b x) =
      (n * i).negOnePow • tm 𝓑 (Cdga.ofComm k A) b ((ξ : M →ₗ[A] A) x) := by
  rw [← ParamExt.tm_one_smul_one_tmk b x, extFunctional_smul n ξ i _ (ParamExt.tm_one_mem hb),
    extFunctional_one_tmk, smul_eq_mul, ParamExt.tm_one_mul_one_tm]

/-- The constant family of the cochain which is given by a linear functional `ξ` is the cochain
which is given by the extension of `ξ`. -/
theorem constFamily_linearCochain (n : ℤ) (ξ : linearFunctionals 𝓜 n) :
    (constFamily 𝓑 𝓜 n (linearCochain 𝓜 n ξ) :
      GSym (𝓜.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 (Cdga.ofComm k A)) =
      extFunctional 𝓑 n ξ ∘ₗ letter (𝓜.tensor 𝓑).gr := by
  refine isLin_tensor_ext (constFamily 𝓑 𝓜 n (linearCochain 𝓜 n ξ)).2.2
    (fun i a ha y c ↦ ?_) fun c ↦ ?_
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, letter_ι_mul, letter_ι_mul,
      map_smul (extFunctional 𝓑 n ξ) (counit _ c), map_smul (extFunctional 𝓑 n ξ) (counit _ c),
      extFunctional_smul n ξ i a ha, smul_comm a, smul_comm (counit _ c)]
  · rw [constFamily_incS, LinearMap.comp_apply, ParamExt.incS_letter, extFunctional_one_tmk,
      linearCochain_apply]

/-- Let `F` be a map of degree zero from words to `𝓑 ⊗ 𝓜` which vanishes on the empty word. On the
image of a word `c` under the map of coalgebras of `F`, the constant family of the cochain which is
given by a linear functional `ξ` has the value `(1 ⊗ ξ) (F c)`. -/
theorem constFamily_linearCochain_expo [Algebra ℚ k] {U : Type*} [AddCommGroup U] [Module k U]
    {𝒰 : ℤ → Submodule k U} [Decomposition 𝒰] {F : GSym 𝒰 →ₗ[k] TMod 𝓑 𝓜}
    (hF : IsHomog (GSym.gr 𝒰) (𝓜.tensor 𝓑).gr 0 F) (hF1 : F 1 = 0) (n : ℤ)
    (ξ : linearFunctionals 𝓜 n) (c : GSym 𝒰) :
    (constFamily 𝓑 𝓜 n (linearCochain 𝓜 n ξ) :
      GSym (𝓜.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 (Cdga.ofComm k A)) (expo F c) =
      extFunctional 𝓑 n ξ (F c) := by
  rw [constFamily_linearCochain, LinearMap.comp_apply, letter_expo hF hF1]

/-- The coordinate `i` of a homogeneous dual basis, as a linear functional. -/
noncomputable def DualBasis.coordFunctional (𝓔 : DualBasis 𝓜) (i : 𝓔.I) :
    linearFunctionals 𝓜 (-𝓔.deg i) :=
  ⟨(FunLike.evalLinearMap A (𝓔.I →₀ A) i : (𝓔.I →₀ A) →ₗ[A] A) ∘ₗ 𝓔.coord, fun j hj x hx ↦
    (Cdga.mem_ofComm_gr.1 (𝓔.coord_mem hx i)).resolve_left (by omega)⟩

/-- **The extensions of the linear functionals separate the points of `𝓑 ⊗ 𝓜`** if `𝓜` has a
homogeneous dual basis. -/
theorem eq_of_extFunctional_eq (𝓔 : DualBasis 𝓜) {y y' : TMod 𝓑 𝓜}
    (h : ∀ n ξ, extFunctional 𝓑 n ξ y = extFunctional 𝓑 n ξ y') : y = y' := by
  refine sub_eq_zero.1 ((𝓔.tensor 𝓑).eq_zero_of_gradedCoord fun i ↦ ?_)
  have key : (𝓔.tensor 𝓑).gradedCoord i =
      extFunctional 𝓑 (-𝓔.deg i) (𝓔.coordFunctional i) := by
    refine tmk_ext fun m j b hb x hx ↦ ?_
    rw [extFunctional_tmk _ _ hb]
    change _ = _ • tm 𝓑 (Cdga.ofComm k A) b (𝓔.coord x i)
    have hc : tm 𝓑 (Cdga.ofComm k A) b (𝓔.coord x i) ∈ (𝓑.tensor (Cdga.ofComm k A)).gr m := by
      rcases Cdga.mem_ofComm_gr.1 (𝓔.coord_mem hx i) with h | h
      · have := tm_mem (𝓐 := Cdga.ofComm k A) hb (𝓔.coord_mem hx i)
        rwa [h, add_zero] at this
      · rw [h, map_zero]; exact zero_mem _
    refine (sg_apply (𝒲 := (𝓑.tensor (Cdga.ofComm k A)).gr) hc (𝓔.deg i)).trans ?_
    congr 1
    rw [neg_mul, Int.negOnePow_neg]
  rw [key, map_sub, h, sub_self]

/-- If `𝓑` has no elements of degree greater than `N`, then the same holds for `𝓑 ⊗ A`. -/
theorem tensor_ofComm_gr_eq_bot {N : ℤ} (hN : ∀ i, N < i → 𝓑.gr i = ⊥) (i : ℤ) (hi : N < i) :
    (𝓑.tensor (Cdga.ofComm k A)).gr i = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦
    eq_of_mem_tensorGr .id 0 (fun a b hab u hu v hv ↦ ?_) hx
  rcases Cdga.mem_ofComm_gr.1 hv with rfl | rfl
  · rw [hN a (by omega), Submodule.mem_bot] at hu
    simp [hu]
  · simp

/-- **Taylor coefficients with parameters.** Let `𝓜` be a graded projective module over `A` which is
finitely generated in each degree, and let the degrees of the elements of `𝓑` lie between `0` and
`N`. Let `χ n` be maps which send a linear functional of degree `n` on `𝓜` to a cochain of degree
`n` on a graded module `𝓥` over `𝓑 ⊗ A`, and which are linear over `A`. Then there is a multilinear
map `F` of degree zero from the words of `𝓥` to `𝓑 ⊗ 𝓜` such that the extension of each linear
functional `ξ` of degree `n` has the value `χ n ξ c` on `F c`. For an element `c` of degree `i` it
is `F c = ∑ ± χ (e^l) c • (1 ⊗ e_l)`, where the sum is over finite dual bases `e_l`, `e^l` of the
parts of `𝓜` of the degrees `i - N, …, i`. -/
theorem exists_taylor_tensor {V : Type*} [Module.Projective A M] (fin : ∀ i, (𝓜.baseGr i).FG)
    (h𝓑 : 𝓑.IsNonneg) {N : ℤ} (hN : ∀ i, N < i → 𝓑.gr i = ⊥)
    [AddCommGroup V] [Module k V] [Module (TAlg 𝓑 (Cdga.ofComm k A)) V]
    {𝓥 : GrModule (𝓑.tensor (Cdga.ofComm k A)) V}
    (χ : ∀ n, linearFunctionals 𝓜 n →ₗ[k] cochains 𝓥 n)
    (hχ : ∀ n (a : A) ξ, (χ n (a • ξ) : GSym 𝓥.gr →ₗ[k] TAlg 𝓑 (Cdga.ofComm k A)) =
      tm 𝓑 (Cdga.ofComm k A) 1 a • (χ n ξ : GSym 𝓥.gr →ₗ[k] TAlg 𝓑 (Cdga.ofComm k A))) :
    ∃ F : GSym 𝓥.gr →ₗ[k] TMod 𝓑 𝓜, IsHomog (GSym.gr 𝓥.gr) (𝓜.tensor 𝓑).gr 0 F ∧ IsLin 𝓥 0 F ∧
      ∀ n ξ c, extFunctional 𝓑 n ξ (F c) =
        (χ n ξ : GSym 𝓥.gr →ₗ[k] TAlg 𝓑 (Cdga.ofComm k A)) c := by
  obtain ⟨𝓔⟩ := nonempty_dualBasis_of_projective 𝓜
  exact exists_taylor_of_extension (𝓜' := 𝓜.tensor 𝓑) fin
    (Cdga.IsNonneg.tensor h𝓑 (Cdga.isFormAlgebra_ofComm k A).isNonneg)
    (tensor_ofComm_gr_eq_bot hN) ((Cdga.Functions.ofComm k A).tensor 𝓑) (j := tmk 𝓑 𝓜 1)
    (fun i x hx ↦ tmk_one_mem hx) (E := extFunctional 𝓑) extFunctional_smul extFunctional_one_tmk
    (fun y y' h ↦ eq_of_extFunctional_eq 𝓔 h) χ hχ

end Extensions

/-! ### The dictionary with parameters -/

section Dictionary

variable {k A B W M V : Type*} [CommRing k] [Algebra ℚ k] [CommRing A] [Algebra k A] [Ring B]
  [Algebra k B] {𝓑 : Cdga k B} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [AddCommGroup V] [Module k V]
  [Module (TAlg 𝓑 (Cdga.ofComm k A)) V] {𝓦 : DGModule (Cdga.ofComm k A) W}
  {𝓜 : DGModule (Cdga.ofComm k A) M} {𝓥 : GrModule (𝓑.tensor (Cdga.ofComm k A)) V}
  {s : LInfAlgebroid 𝓦.toGrModule} {hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x}
  {t : LInfAlgebroid 𝓜.toGrModule} {ht : ∀ x, t.q (ι 𝓜.gr x) = 𝓜.d x} {r : LInfAlgebroid 𝓥}

/-- **The Taylor coefficients in terms of the family of pull-backs.** The extension `1 ⊗ ξ` of a
linear functional `ξ` on `𝓜` sends the Taylor coefficient `K c` of an `L∞`-morphism `K` with
parameters to the value on `c` of the image of `ξ ∘ letter` under the family of pull-backs. -/
theorem onCochains_ceFamily_linearCochain
    (K : LInfHom r.toPreLInfAlgebroid (t.tensor 𝓑 ht).toPreLInfAlgebroid) (n : ℤ)
    (ξ : linearFunctionals 𝓜.toGrModule n) (c : GSym 𝓥.gr) :
    ((ceFamily K).onCochains n (linearCochain 𝓜.toGrModule n ξ) :
      GSym 𝓥.gr →ₗ[k] TAlg 𝓑 (Cdga.ofComm k A)) c = extFunctional 𝓑 n ξ (K.F c) := by
  rw [onCochains_ceFamily]
  exact constFamily_linearCochain_expo K.isHomog_F K.F_one n ξ c

variable [Module.Projective A M]

/-- **An `L∞`-morphism with parameters is determined by its family of pull-backs.** Here `𝓜` is a
graded projective module. There are no hypotheses on its degrees and ranks or on the algebra `𝓑` of
parameters. -/
theorem ceFamily_injective :
    Function.Injective (ceFamily (𝓑 := 𝓑) (t := t) (ht := ht) (r := r)) := fun K L h ↦ by
  obtain ⟨𝓔⟩ := nonempty_dualBasis_of_projective 𝓜.toGrModule
  refine LInfHom.ext (LinearMap.ext fun c ↦ eq_of_extFunctional_eq 𝓔 fun n ξ ↦ ?_)
  rw [← onCochains_ceFamily_linearCochain, ← onCochains_ceFamily_linearCochain, h]

variable (neg : ∀ i, 0 ≤ i → 𝓜.gr i = ⊥) (fin : ∀ i, (𝓜.toGrModule.baseGr i).FG)
  (h𝓑 : 𝓑.IsNonneg) (h𝓑' : ∃ N : ℤ, ∀ i, N < i → 𝓑.gr i = ⊥)

include neg fin h𝓑 h𝓑' in
/-- **Pointed families of homomorphisms come from `L∞`-morphisms with parameters.** Let `t` be an
`L∞`-algebroid on a dg module `𝓜` over a commutative algebra `A`. Let `𝓜` be graded projective, zero
in all degrees `i ≥ 0` and finitely generated in each degree. Let the degrees of the elements of `𝓑`
be nonnegative and bounded. Let `H` be a homomorphism of dg algebras from the Chevalley–Eilenberg
algebra of `t` to the families of cochains on an `L∞`-algebroid `s` with the parameters `𝓑`. If `H`
is the identity on functions and pointed, then it is the family of pull-backs along an
`L∞`-morphism from `s` to `t` with the parameters `𝓑`. -/
theorem exists_ceFamily_eq {H : CdgaHom (ceCdga t) (ceCdga (s.tensor 𝓑 hs))}
    (hH : H.IsOver (ceFunctions t) (ceFamilyFunctions (s.tensor 𝓑 hs))) (hp : IsPointedFamily H) :
    ∃ K : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (t.tensor 𝓑 ht).toPreLInfAlgebroid,
      ceFamily K = H := by
  obtain ⟨N, hN⟩ := h𝓑'
  obtain ⟨𝓔⟩ := nonempty_dualBasis_of_projective 𝓜.toGrModule
  -- the Taylor coefficients
  obtain ⟨F, hF, hF', h⟩ := exists_taylor_tensor fin h𝓑 hN
    (fun n ↦ H.onCochains n ∘ₗ linearCochain 𝓜.toGrModule n)
    fun n a ξ ↦ CdgaHom.IsOver.onCochains_smul hH a (linearCochain 𝓜.toGrModule n ξ)
  -- they vanish on the empty word, because `H` is pointed
  have hF1 : F 1 = 0 := eq_of_extFunctional_eq 𝓔 fun n ξ ↦ by
    rw [h, map_zero]
    exact (isPointedFamily_iff_onCochains.1 hp n _).trans
      (by rw [linearCochain_apply_one, map_zero])
  -- the pull-back of constant families along `F` is `H`, because it agrees with `H` on generators
  have hpull : H.toAlgHom = (pull hF hF1 hF').comp (ceConst 𝓑 t ht).toAlgHom := by
    refine CEAlg.algHom_ext neg fin (fun a ↦ ?_) fun n ξ ↦ ?_
    · refine (hH a).trans (Eq.symm ((congrArg (pull hF hF1 hF')
        (ceConst_isOver t ht (Cdga.Functions.ofComm k A) a)).trans ?_))
      refine (pull_ofCochain hF hF1 hF' _).trans (congrArg (ofCochain 0) (Subtype.ext ?_))
      exact constCochain_comp_expo hF hF1 (tm 𝓑 (Cdga.ofComm k A) 1 a)
    · rw [AlgHom.comp_apply, ceConst_ofCochain, pull_ofCochain, ← H.ofCochain_onCochains]
      exact congrArg (ofCochain n) (Subtype.ext (LinearMap.ext fun c ↦
        (h n ξ c).symm.trans (constFamily_linearCochain_expo hF hF1 n ξ c).symm))
  have hψ {n : ℤ} (ψ : cochains 𝓜.toGrModule n) : H.toAlgHom (ofCochain n ψ) =
      pull hF hF1 hF' ((ceConst 𝓑 t ht).toAlgHom (ofCochain n ψ)) :=
    DFunLike.congr_fun hpull _
  -- so the pull-back along `F` commutes with the differentials of constant families
  have hd {n : ℤ} (ψ : cochains 𝓜.toGrModule n) :
      (s.tensor 𝓑 hs).ceD n ((constFamily 𝓑 𝓜.toGrModule n ψ :
        GSym (𝓜.toGrModule.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 (Cdga.ofComm k A)) ∘ₗ expo F) =
      (t.tensor 𝓑 ht).ceD n (constFamily 𝓑 𝓜.toGrModule n ψ :
        GSym (𝓜.toGrModule.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 (Cdga.ofComm k A)) ∘ₗ expo F := by
    have h₁ := H.map_d (ofCochain n ψ)
    rw [ceCdga_d_ofCochain, hψ, hψ, ← ceCdga_d_ofCochain, (ceConst 𝓑 t ht).map_d,
      ceConst_ofCochain, ceCdga_d_ofCochain, pull_ofCochain, pull_ofCochain,
      ceCdga_d_ofCochain] at h₁
    exact (congrArg Subtype.val (ofCochain_injective (n + 1) h₁)).symm
  -- the anchors of functions, and then of all elements of `𝓑 ⊗ A`
  have hQ₁ (a : A) (z) : (s.tensor 𝓑 hs).Q (tm 𝓑 (Cdga.ofComm k A) 1 a) z =
      (t.tensor 𝓑 ht).Q (tm 𝓑 (Cdga.ofComm k A) 1 a) (expo F z) := by
    have h₁ := hd ⟨constCochain 𝓜.gr a, constCochain_mem_cochains (Cdga.mem_ofComm_gr_zero a)⟩
    rw [constFamily_constCochain (Cdga.mem_ofComm_gr_zero a), constCochain_comp_expo hF hF1,
      PreLInfAlgebroid.ceD_const, PreLInfAlgebroid.ceD_const] at h₁
    exact LinearMap.congr_fun h₁ z
  have hQ (a : TAlg 𝓑 (Cdga.ofComm k A)) (z) :
      (s.tensor 𝓑 hs).Q a z = (t.tensor 𝓑 ht).Q a (expo F z) := by
    refine LinearMap.congr_fun (f := (s.tensor 𝓑 hs).Q.flip z)
      (g := (t.tensor 𝓑 ht).Q.flip (expo F z)) (tm_ext fun i j b hb a ha ↦ ?_) a
    change (s.tensor 𝓑 hs).Q (tm 𝓑 (Cdga.ofComm k A) b a) z =
      (t.tensor 𝓑 ht).Q (tm 𝓑 (Cdga.ofComm k A) b a) (expo F z)
    rw [← ParamExt.tm_one_mul_one_tm b a,
      ParamExt.anchor_tm_mul (fun _ _ _ h _ h' ↦ (s.tensor 𝓑 hs).Q_mul h h')
        (ParamExt.tensor_Q_tm_one s hs) hb,
      ParamExt.anchor_tm_mul (fun _ _ _ h _ h' ↦ (t.tensor 𝓑 ht).Q_mul h h')
        (ParamExt.tensor_Q_tm_one t ht) hb, hQ₁, counit_expo hF hF1]
  refine ⟨.ofPull hF hF1 hF' hQ (I := Σ n, linearFunctionals 𝓜.toGrModule n)
    (fun ξ ↦ extFunctional 𝓑 ξ.1 ξ.2) (fun ξ ↦ ξ.1)
    (fun x y h ↦ eq_of_extFunctional_eq 𝓔 fun n ξ ↦ h ⟨n, ξ⟩) fun ξ ↦ ?_, ?_⟩
  · rw [← constFamily_linearCochain]
    exact hd (linearCochain 𝓜.toGrModule ξ.1 ξ.2)
  · refine ceCdga_hom_ext fun n ψ ↦ (ceFamily_ofCochain _ ψ).trans (Eq.trans ?_ (hψ ψ).symm)
    rw [ceConst_ofCochain, pull_ofCochain]
    rfl

/-- **The polynomial dictionary with parameters.** Let `s` and `t` be `L∞`-algebroids on dg modules
`𝓦` and `𝓜` over a commutative algebra `A`. Let `𝓜` be graded projective, zero in all degrees
`i ≥ 0` and finitely generated in each degree. Let `𝓑` be an algebra of parameters whose degrees are
nonnegative and bounded. Then the family of pull-backs is a bijection from the `L∞`-morphisms from
`s` to `t` with the parameters `𝓑` onto the homomorphisms of dg algebras from the
Chevalley–Eilenberg algebra of `t` to the families of cochains on `s` with the parameters `𝓑` which
are the identity on functions and pointed.

The families have values in the cochains on `𝓑 ⊗ s`. In the paper they have values in the tensor
product of the Chevalley–Eilenberg algebra of `s` with `𝓑`. If `𝓑` is a projective module over `k`,
for example because `k` is a field, and if `𝓦` is zero in all degrees `i ≥ 0` and finitely generated
in each degree, then the two algebras agree, and the dictionary in the form of the paper is
`HolFol.ceFamilyEquivTensor`. -/
noncomputable def ceFamilyEquiv :
    LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (t.tensor 𝓑 ht).toPreLInfAlgebroid ≃
      {H : CdgaHom (ceCdga t) (ceCdga (s.tensor 𝓑 hs)) //
        H.IsOver (ceFunctions t) (ceFamilyFunctions (s.tensor 𝓑 hs)) ∧ IsPointedFamily H} :=
  .ofBijective (fun K ↦ ⟨ceFamily K, ceFamily_isOver K _, isPointedFamily_ceFamily K⟩)
    ⟨fun _ _ h ↦ ceFamily_injective (congrArg Subtype.val h), fun H ↦ by
      obtain ⟨K, hK⟩ := exists_ceFamily_eq neg fin h𝓑 h𝓑' H.2.1 H.2.2
      exact ⟨K, Subtype.ext hK⟩⟩

theorem ceFamilyEquiv_apply
    (K : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (t.tensor 𝓑 ht).toPreLInfAlgebroid) :
    (ceFamilyEquiv neg fin h𝓑 h𝓑' K : CdgaHom (ceCdga t) (ceCdga (s.tensor 𝓑 hs))) = ceFamily K :=
  rfl

end Dictionary

/-! ### The mapping spaces -/

open CategoryTheory SimplicialCategory

section Space

/-- The degrees of the polynomial forms on a simplex are bounded. -/
theorem exists_formCdga_gr_eq_bot (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ) :
    ∃ N : ℤ, ∀ i, N < i → (formCdga k n).gr i = ⊥ := by
  have h2 : IsUnit (2 : k) :=
    map_ofNat (algebraMap ℚ k) 2 ▸ (IsUnit.mk0 (2 : ℚ) two_ne_zero).map (algebraMap ℚ k)
  obtain ⟨N, hN⟩ := formCdga_bounded k h2 n
  exact ⟨N, fun i hi ↦ hN i hi.le⟩

variable {k A W M : Type u} [Field k] [CommRing A] [Algebra k A] [AddCommGroup W] [Module k W]
  [Module A W] [IsScalarTower k A W] [AddCommGroup M] [Module k M] [Module A M]
  {𝓦 : DGModule (Cdga.ofComm k A) W} {s : LInfAlgebroid 𝓦.toGrModule}
  (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)

/-- **The simplicial set of pointed polynomial families of homomorphisms.** Let `s` and `t` be
`L∞`-algebroids over a commutative algebra `A`. An `n`-simplex is a homomorphism of dg algebras from
the Chevalley–Eilenberg algebra of `t` to the cochains on `Ω (Δ ^ n) ⊗ s` which is the identity on
functions and pointed. These cochains are the families of cochains on `s` with the polynomial forms
on the `n`-simplex as parameters. A morphism of the simplex category acts by the pull-back of the
polynomial forms in the coefficients. -/
noncomputable def polyFamilySSet {𝓜 : GrModule (Cdga.ofComm k A) M} (t : LInfAlgebroid 𝓜) :
    SSet.{u} where
  obj a := {H : CdgaHom (ceCdga t) (ceCdga (s.tensor (formCdga k a.unop.len) hs)) //
    H.IsOver (ceFunctions t) (ceFamilyFunctions (s.tensor (formCdga k a.unop.len) hs)) ∧
      IsPointedFamily H}
  map f := ↾fun H ↦ ⟨(ceParamMap s hs (formPullback k f.unop)).comp H.1,
    (ceParamMap_isOver s hs (formPullback k f.unop) _).comp H.2.1, H.2.2.map _⟩
  map_id a := ConcreteCategory.hom_ext _ _ fun H ↦ Subtype.ext <|
    (congrArg (fun φ ↦ (ceParamMap s hs φ).comp H.1) (formPullback_id k a.unop)).trans
      (by rw [ceParamMap_id]; rfl)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun H ↦ Subtype.ext <|
    (congrArg (fun φ ↦ (ceParamMap s hs φ).comp H.1)
      (formPullback_comp k g.unop f.unop)).trans (by rw [ceParamMap_comp]; rfl)

/-- A morphism of the simplex category acts on a pointed polynomial family by the change of
parameters along the pull-back of polynomial forms. -/
theorem polyFamilySSet_map {𝓜 : GrModule (Cdga.ofComm k A) M} (t : LInfAlgebroid 𝓜)
    {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) (H : (polyFamilySSet hs t).obj a) :
    Subtype.val ((polyFamilySSet hs t).map f H) =
      (ceParamMap s hs (formPullback k f.unop)).comp (Subtype.val H) := rfl

variable [CharZero k] [IsScalarTower k A M] {𝓜 : DGModule (Cdga.ofComm k A) M}
  {t : LInfAlgebroid 𝓜.toGrModule} (ht : ∀ x, t.q (ι 𝓜.gr x) = 𝓜.d x) [Module.Projective A M]
  (neg : ∀ i, 0 ≤ i → 𝓜.gr i = ⊥) (fin : ∀ i, (𝓜.toGrModule.baseGr i).FG)

/-- **The dictionary for mapping spaces.** Let `s` and `t` be `L∞`-algebroids on dg modules `𝓦` and
`𝓜` over a commutative algebra `A`, and let `𝓜` be graded projective, zero in all degrees `i ≥ 0`
and finitely generated in each degree. Then the mapping space from `s` to `t` is isomorphic to the
simplicial set of pointed polynomial families of homomorphisms from the Chevalley–Eilenberg algebra
of `t` to the Chevalley–Eilenberg algebra of `s`. The isomorphism sends a simplex `K` to its family
of pull-backs.

The families have values in the cochains on `Ω (Δ ^ n) ⊗ s`. In the paper they have values in the
tensor product of the Chevalley–Eilenberg algebra of `s` with `Ω (Δ ^ n)`. If `𝓦` is zero in all
degrees `i ≥ 0` and finitely generated in each degree, then the two algebras agree, and the
statement in the form of the paper is `HolFol.mapSSetIsoTensor`. -/
noncomputable def mapSSetIso : mapSSet hs ht ≅ polyFamilySSet hs t :=
  NatIso.ofComponents (fun a ↦ Equiv.toIso (ceFamilyEquiv neg fin (formCdga_isNonneg k a.unop.len)
    (exists_formCdga_gr_eq_bot k a.unop.len))) fun f ↦
      ConcreteCategory.hom_ext _ _ fun K ↦ Subtype.ext (ceFamily_map (formPullback k f.unop) K)

/-- The isomorphism of `mapSSetIso` sends a simplex `K` of the mapping space to its family of
pull-backs. -/
theorem mapSSetIso_hom_app (a : SimplexCategoryᵒᵖ)
    (K : LInfHom (s.tensor (formCdga k a.unop.len) hs).toPreLInfAlgebroid
      (t.tensor (formCdga k a.unop.len) ht).toPreLInfAlgebroid) :
    Subtype.val ((mapSSetIso hs ht neg fin).hom.app a K) = ceFamily K := rfl

end Space

namespace LInfAlgebroidCat

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
  {X Y : LInfAlgebroidCat (Cdga.ofComm k A)}

/-- **The simplices of the mapping space.** Let `X` and `Y` be `L∞`-algebroids over a commutative
algebra `A`, and let `Y` be projective, in negative degrees and finitely generated in each degree.
Let `H` be a homomorphism of dg algebras from the Chevalley–Eilenberg algebra of `Y` to the families
of cochains on `X` with the polynomial forms on the `n`-simplex as parameters. If `H` is the
identity on functions and pointed, then it is the family of pull-backs along exactly one `n`-simplex
`K` of the mapping space from `X` to `Y`. -/
theorem existsUnique_ceFamily_eq [Module.Projective A Y.carrier] (hY : Y.IsConnective)
    (hY' : Y.IsDegreewiseFinite) {n : ℕ}
    {H : CdgaHom (ceCdga Y.str) (ceCdga (X.str.tensor (formCdga k n) X.str_ι))}
    (hH : H.IsOver (ceFunctions Y.str) (ceFamilyFunctions (X.str.tensor (formCdga k n) X.str_ι)))
    (hp : IsPointedFamily H) :
    ∃! K : LInfHom (X.str.tensor (formCdga k n) X.str_ι).toPreLInfAlgebroid
      (Y.str.tensor (formCdga k n) Y.str_ι).toPreLInfAlgebroid, ceFamily K = H := by
  obtain ⟨K, hK⟩ := exists_ceFamily_eq (ht := Y.str_ι) hY hY' (formCdga_isNonneg k n)
    (exists_formCdga_gr_eq_bot k n) hH hp
  exact ⟨K, hK, fun L hL ↦ ceFamily_injective (hL.trans hK.symm)⟩

/-- **The mapping spaces in terms of cochains.** Let `X` and `Y` be `L∞`-algebroids over a
commutative algebra `A`, and let `Y` be projective, in negative degrees and finitely generated in
each degree. Then the mapping space from `X` to `Y` is isomorphic to the simplicial set of pointed
polynomial families of homomorphisms from the Chevalley–Eilenberg algebra of `Y` to the
Chevalley–Eilenberg algebra of `X`.

The families have values in the cochains on `Ω (Δ ^ n) ⊗ X`. In the paper they have values in the
tensor product of the Chevalley–Eilenberg algebra of `X` with `Ω (Δ ^ n)`. If `X` lies in negative
degrees and is finitely generated in each degree, then the two algebras agree, and the statement in
the form of the paper is `HolFol.LInfAlgebroidCat.mapSSetIsoTensor`. -/
noncomputable def mapSSetIso [Module.Projective A Y.carrier] (hY : Y.IsConnective)
    (hY' : Y.IsDegreewiseFinite) :
    mapSSet X.str_ι Y.str_ι ≅ polyFamilySSet X.str_ι Y.str :=
  HolFol.mapSSetIso X.str_ι Y.str_ι hY hY'

/-- The isomorphism of `LInfAlgebroidCat.mapSSetIso` sends a simplex of the mapping space to its
family of pull-backs. -/
theorem mapSSetIso_hom_app [Module.Projective A Y.carrier] (hY : Y.IsConnective)
    (hY' : Y.IsDegreewiseFinite) (a : SimplexCategoryᵒᵖ)
    (K : LInfHom (X.str.tensor (formCdga k a.unop.len) X.str_ι).toPreLInfAlgebroid
      (Y.str.tensor (formCdga k a.unop.len) Y.str_ι).toPreLInfAlgebroid) :
    Subtype.val ((mapSSetIso (X := X) hY hY').hom.app a K) = ceFamily K := rfl

/-- **The reduced polynomial dictionary.** Let `X` and `Y` be `L∞`-algebroids in negative degrees
over a commutative algebra `A`. Let `Y` be projective and finitely generated in each degree. Then
the simplicial set of the `L∞`-morphisms over `A` from `X` to the connective covers of the
extensions of `Y` with constant anchor to the polynomial forms on the simplices is isomorphic to the
simplicial set of pointed polynomial families of homomorphisms from the Chevalley–Eilenberg algebra
of `Y` to the Chevalley–Eilenberg algebra of `X`. The isomorphism sends a morphism to the pull-back
of cochains along this morphism (`HolFol.LInfAlgebroidCat.onCochains_mapPolyIso`).

The hypothesis `h` that `Y` has no higher anchors is automatic, because `Y` lies in negative degrees
(`HolFol.LInfAlgebroidCat.IsConnective.strictAnchor`). It is an argument because the definition of
`mapPoly` uses it.

The families have values in the cochains on `Ω (Δ ^ n) ⊗ X`. In the paper they have values in the
tensor product of the Chevalley–Eilenberg algebra of `X` with `Ω (Δ ^ n)`. If `X` is finitely
generated in each degree, then the two algebras agree, and the statement in the form of the paper is
`HolFol.LInfAlgebroidCat.mapPolyIsoTensor`. -/
noncomputable def mapPolyIso [Module.Projective A Y.carrier] (hX : X.IsConnective)
    (hY : Y.IsConnective) (hY' : Y.IsDegreewiseFinite) (h : Y.str.StrictAnchor) :
    mapPoly X Y h ≅ polyFamilySSet X.str_ι Y.str :=
  (exists_iso_mapPoly Y h hX).choose.symm ≪≫ mapSSetIso hY hY'

section

variable [Module.Projective A Y.carrier] (hX : X.IsConnective) (hY : Y.IsConnective)
  (hY' : Y.IsDegreewiseFinite) (h : Y.str.StrictAnchor) (a : SimplexCategoryᵒᵖ)
  (F : X ⟶ (Y.cotensor h (formCdga k a.unop.len)).connectiveCover) (m : ℤ) (c : GSym X.dg.gr)

/-- **The isomorphism of the dictionary is the pull-back of cochains.** Let `F` be a morphism from
`X` to the connective cover of `Y ⊠ Ω (Δ ^ n)`, and let `H` be the pointed polynomial family of
homomorphisms which belongs to `F`. Let `φ` be a cochain on `Y`, and let `c` be a word of `X`, which
we consider also as a word of `Ω (Δ ^ n) ⊗ X`. Then the value of `H φ` on `c` is the value of the
constant family of `φ` on the image of `c` under the map of coalgebras of `F`. -/
theorem onCochains_mapPolyIso (φ : cochains Y.dg.toGrModule m) :
    ((Subtype.val ((mapPolyIso hX hY hY' h).hom.app a F)).onCochains m φ :
      GSym (X.dg.toGrModule.tensor (formCdga k a.unop.len)).gr →ₗ[k]
        TAlg (formCdga k a.unop.len) (Cdga.ofComm k A)) (incS _ _ c) =
      (constFamily (formCdga k a.unop.len) Y.dg.toGrModule m φ :
        GSym (Y.dg.toGrModule.tensor (formCdga k a.unop.len)).gr →ₗ[k]
          TAlg (formCdga k a.unop.len) (Cdga.ofComm k A))
        (expo (Y.cotensorIncl h _ ∘ₗ LInfHom.F (F ≫ connectiveCoverι _)) c) := by
  have he := (exists_iso_mapPoly Y h hX).choose_spec
  set e := (exists_iso_mapPoly Y h hX).choose
  let K : LInfHom (X.str.tensor (formCdga k a.unop.len) X.str_ι).toPreLInfAlgebroid
    (Y.str.tensor (formCdga k a.unop.len) Y.str_ι).toPreLInfAlgebroid := e.inv.app a F
  have hK : e.hom.app a K = F := (e.app a).inv_hom_id_apply F
  change ((ceFamily K).onCochains m φ :
    GSym (X.dg.toGrModule.tensor (formCdga k a.unop.len)).gr →ₗ[k]
      TAlg (formCdga k a.unop.len) (Cdga.ofComm k A)) _ = _
  rw [onCochains_ceFamily, LinearMap.comp_apply, incS, expo_map]
  refine congrArg (fun G ↦ (constFamily (formCdga k a.unop.len) Y.dg.toGrModule m φ :
    GSym (Y.dg.toGrModule.tensor (formCdga k a.unop.len)).gr →ₗ[k]
      TAlg (formCdga k a.unop.len) (Cdga.ofComm k A)) (expo G c)) (LinearMap.ext fun x ↦ ?_)
  rw [← hK]
  exact (he a K x).symm

/-- **The Taylor coefficients in terms of the family of homomorphisms.** Let `F` be a morphism from
`X` to the connective cover of `Y ⊠ Ω (Δ ^ n)`, and let `H` be the pointed polynomial family of
homomorphisms which belongs to `F`. Then `(1 ⊗ ξ) (F c) = H (ξ ∘ letter) c` for all linear
functionals `ξ` on `Y` and all words `c` of `X`. These equations determine the Taylor coefficients
`F c`, because the extensions `1 ⊗ ξ` of the linear functionals separate the points of
`Ω (Δ ^ n) ⊗ Y` (`HolFol.eq_of_extFunctional_eq`). -/
theorem onCochains_mapPolyIso_linearCochain (ξ : linearFunctionals Y.dg.toGrModule m) :
    ((Subtype.val ((mapPolyIso hX hY hY' h).hom.app a F)).onCochains m (linearCochain _ m ξ) :
      GSym (X.dg.toGrModule.tensor (formCdga k a.unop.len)).gr →ₗ[k]
        TAlg (formCdga k a.unop.len) (Cdga.ofComm k A)) (incS _ _ c) =
      extFunctional _ m ξ (Y.cotensorIncl h _ (LInfHom.F (F ≫ connectiveCoverι _) c)) := by
  rw [onCochains_mapPolyIso]
  exact constFamily_linearCochain_expo (fun i x hx ↦ Y.cotensorIncl_mem h _ _ _
    (LInfHom.isHomog_F (F ≫ connectiveCoverι _) i x hx))
      ((congrArg (Y.cotensorIncl h _) (LInfHom.F_one (F ≫ connectiveCoverι _))).trans
        (map_zero _)) m ξ c

end

/-! ### Edges of the mapping space -/

/-- **Pointed homotopies with values in the cylinder of cochains.** Let `X` and `Y` lie in negative
degrees. A homomorphism from the Chevalley–Eilenberg algebra of `Y` to the cylinder of cochains on
`X` is a pointed homotopy if and only if it is the identity on functions and a pointed family of
homomorphisms over the interval. The reason is that the words of `X` of degree zero are the
multiples of the empty word. -/
theorem isPointed_ceCylinder_iff (hX : X.IsConnective) (hY : Y.IsConnective)
    {H : CdgaHom (ceCdga Y.str) (ceCdga (X.str.tensor (formCdga k 1) X.str_ι))} :
    (ceCylinder hX).IsPointed (ceFunctions Y.str) H ↔
      H.IsOver (ceFunctions Y.str) (ceFamilyFunctions (X.str.tensor (formCdga k 1) X.str_ι)) ∧
        IsPointedFamily H := by
  refine ⟨fun h ↦ ⟨h.isOver, (isPointedFamily_iff_of_pos hY h.isOver).2 fun n hn ψ ↦ ?_⟩,
    fun h ↦ ⟨h.1, fun n hn b hb ↦ ?_⟩⟩
  · have h₁ : H.toAlgHom (ofCochain n ψ) ∈ ceFil (formCdga k 1) X.dg.toGrModule 1 :=
      h.map_mem_fil n hn _ (ofCochain_mem_ceCdga_gr Y.str ψ)
    rw [← H.ofCochain_onCochains, ofCochain_mem_ceFil] at h₁
    have h₂ := h₁ 0 (by norm_num) 1 (one_mem_wt _)
    rwa [map_one] at h₂
  · obtain ⟨ψ, rfl⟩ := hb
    change H.toAlgHom (ofCochain n ψ) ∈ ceFil (formCdga k 1) X.dg.toGrModule 1
    rw [← H.ofCochain_onCochains, ofCochain_mem_ceFil]
    intro m hm c hc
    rw [GSym.eq_counit_smul_one_of_mem_gr hX (by push_cast at hm; lia) hc, map_smul, map_smul,
      map_one, (isPointedFamily_iff_of_pos hY h.1).1 h.2 n hn ψ, smul_zero]

/-- **The edges of the mapping space in terms of cochains.** Let `Y` be projective, in negative
degrees and finitely generated in each degree, and let `F` and `G` be morphisms from `X` to `Y`.
There is an edge from `F` to `G` in the mapping space if and only if there is a pointed family of
homomorphisms over the interval, from the Chevalley–Eilenberg algebra of `Y` to the
Chevalley–Eilenberg algebra of `X`, which is the identity on functions and has the values `cePull F`
and `cePull G` at the end points `0` and `1` of the interval. -/
theorem nonempty_edge_iff_exists_family [Module.Projective A Y.carrier] (hY : Y.IsConnective)
    (hY' : Y.IsDegreewiseFinite) {F G : X ⟶ Y} :
    Nonempty (SSet.Edge (homEquiv' X Y F) (homEquiv' X Y G)) ↔
      ∃ H : CdgaHom (ceCdga Y.str) (ceCdga (X.str.tensor (formCdga k 1) X.str_ι)),
        H.IsOver (ceFunctions Y.str) (ceFamilyFunctions (X.str.tensor (formCdga k 1) X.str_ι)) ∧
        IsPointedFamily H ∧ (ceEval X.str X.str_ι (formVertex k 1 0)).comp H = cePull F ∧
        (ceEval X.str X.str_ι (formVertex k 1 1)).comp H = cePull G := by
  rw [nonempty_edge_iff]
  constructor
  · rintro ⟨K, rfl, rfl⟩
    exact ⟨ceFamily K, ceFamily_isOver K _, isPointedFamily_ceFamily K, ceEval_comp_ceFamily _ K,
      ceEval_comp_ceFamily _ K⟩
  · rintro ⟨H, hH, hp, h₀, h₁⟩
    obtain ⟨K, rfl, -⟩ := existsUnique_ceFamily_eq hY hY' hH hp
    rw [ceEval_comp_ceFamily] at h₀ h₁
    exact ⟨K, cePull_injective h₀, cePull_injective h₁⟩

/-- **Edges of the mapping space are pointed polynomial cylinders.** Let `X` and `Y` lie in negative
degrees, and let `Y` be projective and finitely generated in each degree. There is an edge from `F`
to `G` in the mapping space from `X` to `Y` if and only if the pull-backs of cochains along `F` and
`G` are joined by a pointed polynomial cylinder, that is, by a pointed homomorphism to the families
of cochains on `X` over the interval. -/
theorem nonempty_edge_iff_pointedPolynomialHomotopic [Module.Projective A Y.carrier]
    (hX : X.IsConnective) (hY : Y.IsConnective) (hY' : Y.IsDegreewiseFinite) {F G : X ⟶ Y} :
    Nonempty (SSet.Edge (homEquiv' X Y F) (homEquiv' X Y G)) ↔
      PointedPolynomialHomotopic hX (cePull F) (cePull G) := by
  rw [nonempty_edge_iff_exists_family hY hY']
  refine exists_congr fun H ↦ ?_
  rw [isPointed_ceCylinder_iff hX hY, and_assoc]
  rfl

end LInfAlgebroidCat

end HolFol
