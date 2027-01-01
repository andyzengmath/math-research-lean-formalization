module

public import HolFol.Derivations
public import HolFol.OppositeDifferential

/-!
# The signed transport of `L∞`-algebroids

Let `A` be a commutative algebra over `k`, considered as a dg algebra in degree zero. For the
morphisms `k` contains the rational numbers, and for the category `k` is a field of characteristic
zero. Let `s` be an `L∞`-algebroid over `A` on the graded module `𝓦`, and let `β_n` be the
restriction of its brackets `q` to the words with `n` letters. For the relation between `β₁` and the
differential `∂` of the underlying complex there are two conventions, `β₁ = ∂` and `β₁ = -∂`. This
file describes the passage from one convention to the other.

The file `HolFol.OppositeDifferential` contains the same transport for an arbitrary dg algebra. Its
result is a structure over the dg algebra with the opposite differential. Since `A` has no
differential, the result is here again a structure over `A` (`HolFol.Cdga.isOpposite_ofComm`).

**Structures.** The structure `s.signedTransport` has the brackets `(-1) ^ n β_n` and the same
anchor (`HolFol.PreLInfAlgebroid.signedTransport_q_apply`,
`HolFol.PreLInfAlgebroid.anchor_signedTransport`). If there are higher anchors, then the one with
`n` inputs is multiplied by `(-1) ^ (n + 1)` (`HolFol.PreLInfAlgebroid.signedTransport_Q_apply`).
Let `C` be the automorphism of the coalgebra `GSym 𝓦.gr` which multiplies the words with `n` letters
by `(-1) ^ n` (`HolFol.GSym.aritySign`), and let `B` be the coderivation of `q`. Then the
coderivation of the new brackets is `-C B C⁻¹` (`HolFol.PreLInfAlgebroid.coder_signedTransport`):
the values of `B` with one letter are multiplied by `-1` by `C`, and so the part of `-C B C⁻¹` with
values in the letters is `(-1) ^ n β_n` on the words with `n` letters. In particular its square is
zero.

**Morphisms.** Let `F` be an `L∞`-morphism, and let `Φ` be its coalgebra map. The morphism
`F.signedTransport` between the transported structures has the Taylor coefficients
`(-1) ^ (n + 1) F` on the words with `n` letters (`HolFol.LInfHom.signedTransport_F_apply`), and its
coalgebra map is `C Φ C⁻¹` (`HolFol.LInfHom.expo_signedTransport`).

**Results.**

* The transport of structures is an involution
  (`HolFol.LInfAlgebroid.signedTransport_signedTransport`), and it is a bijection on the
  `L∞`-morphisms (`HolFol.LInfHom.signedTransportEquiv`). It preserves the identities, the
  compositions and the first Taylor coefficients (`HolFol.LInfHom.signedTransport_id`,
  `HolFol.LInfHom.signedTransport_comp`, `HolFol.LInfHom.linearPart_signedTransport`).
* So it is an automorphism of the category of `L∞`-algebroids over `A`, whose square is the identity
  (`HolFol.LInfAlgebroidCat.signedTransport`,
  `HolFol.LInfAlgebroidCat.signedTransport_comp_signedTransport`). An `L∞`-morphism is strict if and
  only if its transport is strict (`HolFol.LInfAlgebroidCat.isStrict_signedTransport_iff`).
* This automorphism is isomorphic to the identity functor
  (`HolFol.LInfAlgebroidCat.idIsoSignedTransport`). The isomorphism from `s` to `s.signedTransport`
  is strict, and it multiplies the elements of degree `i` by `(-1) ^ (i + 1)`.

**Algebras with a differential.** For a dg algebra with the differential `d` the same formulas give
`Q' a 1 = -d a`. So they define a structure over the algebra with the opposite differential `-d`,
and not over the given dg algebra (`HolFol.LInfAlgebroidCat.signedTransportOverEquivalence`). If the
scalars are extended to a dg algebra of parameters and the result has to be a structure over the
same dg algebra, then the transport has to be done before the extension.
-/

@[expose] public section

universe u

namespace HolFol

open CategoryTheory DirectSum GSym TensorProduct

/-! ### The transport of the brackets -/

section Brackets

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] {𝓦 : GrModule (Cdga.ofComm k A) W}

variable (k A) in
/-- A commutative algebra in degree zero has the differential zero. So it is opposite to itself. -/
theorem Cdga.isOpposite_ofComm : (Cdga.ofComm k A).IsOpposite (Cdga.ofComm k A) :=
  ⟨rfl, fun _ ↦ neg_zero.symm⟩

namespace PreLInfAlgebroid

/-- The signed transport of the brackets and the anchors. On words with `n` letters the brackets are
multiplied by `(-1) ^ n`, and the Chevalley–Eilenberg differential of the functions is multiplied by
`(-1) ^ (n + 1)`. So the anchor, which is the part with `n = 1`, is not changed. If the module lies
in negative degrees, then there are no other anchors, and `Q` is not changed
(`HolFol.PreLInfAlgebroid.StrictAnchor.signedTransport_Q`). -/
noncomputable def signedTransport (s : PreLInfAlgebroid 𝓦) : PreLInfAlgebroid 𝓦 :=
  s.signedTransportOver (Cdga.isOpposite_ofComm k A)

variable (s : PreLInfAlgebroid 𝓦)

/-- The brackets of the transported structure are `q ∘ C`. -/
theorem signedTransport_q (c : GSym 𝓦.gr) :
    s.signedTransport.q c = s.q (aritySign 𝓦.gr c) := rfl

/-- The differential of the functions for the transported structure is `a ↦ -Q a ∘ C`. -/
theorem signedTransport_Q (a : A) (c : GSym 𝓦.gr) :
    s.signedTransport.Q a c = -s.Q a (aritySign 𝓦.gr c) := rfl

/-- The `n`-ary bracket of the transported structure is the product of `(-1) ^ n` and the given
bracket. -/
theorem signedTransport_q_apply {n : ℕ} {c : GSym 𝓦.gr} (hc : c ∈ ar 𝓦.gr n) :
    s.signedTransport.q c = (n : ℤ).negOnePow • s.q c :=
  s.signedTransportOver_q_apply _ hc

/-- The anchor of arity `n` is multiplied by `(-1) ^ (n + 1)`. -/
theorem signedTransport_Q_apply (a : A) {n : ℕ} {c : GSym 𝓦.gr} (hc : c ∈ ar 𝓦.gr n) :
    s.signedTransport.Q a c = (n + 1 : ℤ).negOnePow • s.Q a c :=
  s.signedTransportOver_Q_apply _ a hc

/-- The unary bracket of the transported structure has the opposite sign. -/
theorem signedTransport_q_ι (x : W) : s.signedTransport.q (ι 𝓦.gr x) = -s.q (ι 𝓦.gr x) :=
  s.signedTransportOver_q_ι _ x

/-- The binary bracket is not changed. -/
theorem signedTransport_q_ι_mul_ι (x y : W) :
    s.signedTransport.q (ι 𝓦.gr x * ι 𝓦.gr y) = s.q (ι 𝓦.gr x * ι 𝓦.gr y) :=
  s.signedTransportOver_q_ι_mul_ι _ x y

/-- The anchor is not changed. -/
@[simp]
theorem anchor_signedTransport : s.signedTransport.anchor = s.anchor :=
  LinearMap.ext fun x ↦ Derivation.ext fun a ↦
    s.signedTransportOver_Q_ι (Cdga.isOpposite_ofComm k A) a x

variable {s} in
/-- If there are no higher anchors, then the transport does not change the differential of the
functions. -/
theorem StrictAnchor.signedTransport_Q (h : s.StrictAnchor) (a : A) (c : GSym 𝓦.gr) :
    s.signedTransport.Q a c = s.Q a c := by
  have h₀ : (Cdga.ofComm k A).d a = 0 := rfl
  rw [PreLInfAlgebroid.signedTransport_Q, h.Q_apply, h.Q_apply a c, h₀, smul_zero, smul_zero,
    zero_add, zero_add, letter_aritySign, map_neg, map_neg, neg_neg]

variable {s} in
/-- If there are no higher anchors, then the transported structure has no higher anchors. -/
theorem StrictAnchor.signedTransport (h : s.StrictAnchor) : s.signedTransport.StrictAnchor :=
  h.signedTransportOver _

/-- The coderivation of the transported structure is `-C b C⁻¹`, where `b` is the coderivation of
the given structure. -/
theorem coder_signedTransport (c : GSym 𝓦.gr) :
    coder s.signedTransport.q c = -aritySign 𝓦.gr (coder s.q (aritySign 𝓦.gr c)) :=
  s.coder_signedTransportOver _ c

/-- The signed transport is an involution. -/
@[simp]
theorem signedTransport_signedTransport : s.signedTransport.signedTransport = s :=
  s.signedTransportOver_signedTransportOver _

end PreLInfAlgebroid

namespace LInfAlgebroid

/-- **The signed transport of an `L∞`-algebroid.** The brackets with `n` inputs are multiplied by
`(-1) ^ n`, and the anchor is not changed. If there are higher anchors, then the one with `n` inputs
is multiplied by `(-1) ^ (n + 1)` (`HolFol.PreLInfAlgebroid.signedTransport_Q_apply`). The
coderivation of the new brackets is `-C B C⁻¹`, where `B` is the coderivation of the given brackets
and `C` multiplies the words with `n` letters by `(-1) ^ n`. So its square is zero, which gives the
Jacobi identities. -/
noncomputable def signedTransport (s : LInfAlgebroid 𝓦) : LInfAlgebroid 𝓦 :=
  s.signedTransportOver (Cdga.isOpposite_ofComm k A)

variable (s : LInfAlgebroid 𝓦)

/-- The underlying structure without the Jacobi identities is the signed transport of the given
one. -/
@[simp]
theorem toPreLInfAlgebroid_signedTransport :
    s.signedTransport.toPreLInfAlgebroid = s.toPreLInfAlgebroid.signedTransport := rfl

/-- The signed transport of `L∞`-algebroids is an involution. -/
@[simp]
theorem signedTransport_signedTransport : s.signedTransport.signedTransport = s :=
  s.signedTransportOver_signedTransportOver _

end LInfAlgebroid

end Brackets

/-! ### The transport of the morphisms -/

section Morphisms

variable {k A : Type*} [CommRing k] [Algebra ℚ k] [CommRing A] [Algebra k A]
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W]
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M]
variable {P : Type*} [AddCommGroup P] [Module k P] [Module A P]
variable {𝓦 : GrModule (Cdga.ofComm k A) W} {𝓜 : GrModule (Cdga.ofComm k A) M}
  {𝓟 : GrModule (Cdga.ofComm k A) P}
variable {s : PreLInfAlgebroid 𝓦} {t : PreLInfAlgebroid 𝓜} {r : PreLInfAlgebroid 𝓟}

namespace LInfHom

/-- **The signed transport of an `L∞`-morphism.** The Taylor coefficient with `n` inputs is
multiplied by `(-1) ^ (n + 1)`. The coalgebra map of the new morphism is `C Φ C⁻¹`, where `Φ` is the
coalgebra map of the given morphism. So it commutes with the coderivations `-C B C⁻¹` of the
transported structures. -/
noncomputable def signedTransport (F : LInfHom s t) :
    LInfHom s.signedTransport t.signedTransport :=
  F.signedTransportOver (Cdga.isOpposite_ofComm k A)

/-- The Taylor coefficients of the transported morphism are `-F ∘ C`. -/
theorem signedTransport_F (F : LInfHom s t) (c : GSym 𝓦.gr) :
    F.signedTransport.F c = -F.F (aritySign 𝓦.gr c) := rfl

/-- The `n`-ary Taylor coefficient of the transported morphism is the product of `(-1) ^ (n + 1)`
and the given Taylor coefficient. -/
theorem signedTransport_F_apply (F : LInfHom s t) {n : ℕ} {c : GSym 𝓦.gr} (hc : c ∈ ar 𝓦.gr n) :
    F.signedTransport.F c = (n + 1 : ℤ).negOnePow • F.F c :=
  F.signedTransportOver_F_apply _ hc

/-- The coalgebra map of the transported morphism is `C Φ C⁻¹`, where `Φ` is the coalgebra map of
the given morphism. -/
theorem expo_signedTransport (F : LInfHom s t) (c : GSym 𝓦.gr) :
    expo F.signedTransport.F c = aritySign 𝓜.gr (expo F.F (aritySign 𝓦.gr c)) :=
  F.expo_signedTransportOver _ c

/-- The first Taylor coefficient is not changed. -/
@[simp]
theorem linearPart_signedTransport (F : LInfHom s t) :
    F.signedTransport.linearPart = F.linearPart :=
  F.linearPart_signedTransportOver _

/-- The signed transport is compatible with the composition. -/
theorem signedTransport_comp [IsScalarTower k A P] (G : LInfHom t r) (F : LInfHom s t) :
    (G.comp F).signedTransport = G.signedTransport.comp F.signedTransport :=
  G.signedTransportOver_comp _ F

/-- The signed transport preserves the identities. -/
theorem signedTransport_id [IsScalarTower k A W] (s : PreLInfAlgebroid 𝓦) :
    (LInfHom.id s).signedTransport = LInfHom.id s.signedTransport :=
  signedTransportOver_id _ s

/-- The signed transport of `L∞`-morphisms is an involution. -/
theorem signedTransport_signedTransport_F (F : LInfHom s t) :
    F.signedTransport.signedTransport.F = F.F :=
  F.signedTransportOver_signedTransportOver_F _

variable (s t) in
/-- **The signed transport is a bijection** from the `L∞`-morphisms `s → t` to the `L∞`-morphisms
of the transported structures. Its inverse is again the signed transport. -/
noncomputable def signedTransportEquiv :
    LInfHom s t ≃ LInfHom s.signedTransport t.signedTransport :=
  signedTransportOverEquiv s t (Cdga.isOpposite_ofComm k A)

/-- The bijection is the signed transport. -/
@[simp]
theorem signedTransportEquiv_apply (F : LInfHom s t) :
    signedTransportEquiv s t F = F.signedTransport := rfl

end LInfHom

variable [IsScalarTower k A W] [IsScalarTower k A M]

omit [Algebra ℚ k] in
/-- The same linear map is a strict morphism of the transported structures. -/
theorem IsStrictHom.signedTransport {p : W →ₗ[A] M} (hp : IsStrictHom s t p) :
    IsStrictHom s.signedTransport t.signedTransport p :=
  hp.signedTransportOver _

/-- The signed transport of a strict morphism is the strict morphism given by the same linear
map. -/
theorem IsStrictHom.signedTransport_toLInfHom {p : W →ₗ[A] M} (hp : IsStrictHom s t p) :
    hp.toLInfHom.signedTransport = hp.signedTransport.toLInfHom :=
  hp.signedTransportOver_toLInfHom _

/-- The `A`-linear map which multiplies the elements of degree `i` by `(-1) ^ (i + 1)`. -/
noncomputable def GrModule.degreeSign (𝓦 : GrModule (Cdga.ofComm k A) W) : W →ₗ[A] W where
  toFun x := -sg 𝓦.gr 1 x
  map_add' x y := by rw [map_add, neg_add]
  map_smul' a x := by
    rw [RingHom.id_apply, smul_neg]
    refine congrArg Neg.neg ?_
    refine LinearMap.congr_fun (f := sg 𝓦.gr 1 ∘ₗ Algebra.lsmul k k W a)
      (g := Algebra.lsmul k k W a ∘ₗ sg 𝓦.gr 1) (hom_ext_of_mem (𝒲 := 𝓦.gr) fun i x hx ↦ ?_) x
    have hax : a • x ∈ 𝓦.gr i := by
      simpa only [zero_add] using 𝓦.smul_mem (Cdga.mem_ofComm_gr_zero a) hx
    change sg 𝓦.gr 1 (a • x) = a • sg 𝓦.gr 1 x
    rw [sg_apply hax, sg_apply hx, smul_comm]

omit [Algebra ℚ k] in
/-- The value of the map `GrModule.degreeSign` on an element of degree `i`. -/
theorem GrModule.degreeSign_apply {i : ℤ} {x : W} (hx : x ∈ 𝓦.gr i) :
    𝓦.degreeSign x = (i + 1).negOnePow • x := by
  change -sg 𝓦.gr 1 x = _
  rw [sg_apply hx, one_mul, Int.negOnePow_succ, Units.neg_smul]

omit [Algebra ℚ k] in
/-- The map `GrModule.degreeSign` has degree zero. -/
theorem GrModule.degreeSign_mem (i : ℤ) (x : W) (hx : x ∈ 𝓦.gr i) :
    𝓦.degreeSign.restrictScalars k x ∈ 𝓦.gr i := by
  rw [LinearMap.restrictScalars_apply, 𝓦.degreeSign_apply hx]
  exact units_smul_mem _ _ hx

omit [Algebra ℚ k] in
/-- On words of degree `i` with `n` letters the map induced by `GrModule.degreeSign` is the
multiplication by `(-1) ^ (i + n)`. -/
theorem GrModule.map_degreeSign (c : GSym 𝓦.gr) :
    GSym.map (𝓦.degreeSign.restrictScalars k) 𝓦.degreeSign_mem c =
      aritySign 𝓦.gr (sg (GSym.gr 𝓦.gr) 1 c) := by
  refine LinearMap.congr_fun (f := (GSym.map (𝓦.degreeSign.restrictScalars k)
    𝓦.degreeSign_mem).toLinearMap) (g := (aritySign 𝓦.gr).toLinearMap ∘ₗ sg (GSym.gr 𝓦.gr) 1)
      (hom_ext ?_ fun i x hx c hc ↦ ?_) c
  · rw [LinearMap.comp_apply, sg_one, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_one,
      map_one]
  · rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply] at hc ⊢
    have h := map_units_smul (aritySign 𝓦.gr).toLinearMap (1 * i).negOnePow
      (ι 𝓦.gr x * sg (GSym.gr 𝓦.gr) 1 c)
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply] at h
    rw [map_ι_mul, hc, LinearMap.restrictScalars_apply, 𝓦.degreeSign_apply hx, sg_ι_mul hx, h,
      aritySign_ι_mul, map_units_smul, one_mul, Int.negOnePow_succ, Units.neg_smul, smul_neg,
      neg_mul, smul_mul_assoc]

omit [Algebra ℚ k] in
/-- The map `GrModule.degreeSign` is an involution. -/
theorem GrModule.degreeSign_degreeSign (x : W) : 𝓦.degreeSign (𝓦.degreeSign x) = x := by
  change -sg 𝓦.gr 1 (-sg 𝓦.gr 1 x) = x
  rw [map_neg, neg_neg, sg_sg, one_add_one_eq_two]
  refine LinearMap.congr_fun (f := sg 𝓦.gr 2) (g := .id)
    (hom_ext_of_mem (𝒲 := 𝓦.gr) fun i x hx ↦ ?_) x
  rw [sg_apply hx, Int.negOnePow_even _ (even_two.mul_right i), one_smul, LinearMap.id_apply]

omit [Algebra ℚ k] in
/-- **The transported structure is isomorphic to the given one.** The strict isomorphism multiplies
the elements of degree `i` by `(-1) ^ (i + 1)`. -/
theorem isStrictHom_degreeSign (s : PreLInfAlgebroid 𝓦) :
    IsStrictHom s s.signedTransport 𝓦.degreeSign := by
  refine ⟨𝓦.degreeSign_mem, fun c ↦ ?_, fun a c ↦ ?_⟩
  · rw [𝓦.map_degreeSign, PreLInfAlgebroid.signedTransport_q, aritySign_aritySign]
    change -sg 𝓦.gr 1 (s.q c) = _
    rw [s.isHomog_q.sg_apply, one_mul, Int.negOnePow_one, Units.neg_smul, one_smul, neg_neg]
  · rw [𝓦.map_degreeSign, PreLInfAlgebroid.signedTransport_Q, aritySign_aritySign]
    refine LinearMap.congr_fun (f := s.Q a) (g := -(s.Q a ∘ₗ sg (GSym.gr 𝓦.gr) 1))
      (hom_ext_of_mem (𝒲 := GSym.gr 𝓦.gr) fun i c hc ↦ ?_) c
    rw [LinearMap.neg_apply, LinearMap.comp_apply, sg_apply hc, map_units_smul]
    by_cases hi : i = -1
    · subst hi
      rw [one_mul, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul, neg_neg]
    · rw [s.Q_eq_zero_of_ne a hi hc, smul_zero, neg_zero]

omit [Algebra ℚ k] in
/-- The inverse of the isomorphism with the transported structure is given by the same linear
map. -/
theorem isStrictHom_degreeSign' (s : PreLInfAlgebroid 𝓦) :
    IsStrictHom s.signedTransport s 𝓦.degreeSign := by
  simpa only [PreLInfAlgebroid.signedTransport_signedTransport] using
    isStrictHom_degreeSign s.signedTransport

/-- The isomorphisms with the transported structures are natural with respect to all
`L∞`-morphisms. -/
theorem LInfHom.signedTransport_comp_degreeSign (F : LInfHom s t) :
    F.signedTransport.comp (isStrictHom_degreeSign s).toLInfHom =
      (isStrictHom_degreeSign t).toLInfHom.comp F :=
  LInfHom.ext <| LinearMap.ext fun c ↦ by
    rw [toLInfHom_comp_F, comp_F]
    have h : expo (ℳ := 𝓦.gr) (isStrictHom_degreeSign s).toLInfHom.F c =
        aritySign 𝓦.gr (sg (GSym.gr 𝓦.gr) 1 c) :=
      (expo_comp_letter _ 𝓦.degreeSign_mem c).trans (𝓦.map_degreeSign c)
    rw [h, signedTransport_F, aritySign_aritySign]
    change _ = -sg 𝓜.gr 1 (F.F c)
    rw [F.isHomog_F.sg_apply, mul_zero, Int.negOnePow_zero, one_smul]

end Morphisms

/-! ### The transport as an automorphism of the category -/

section Modules

variable {k A W : Type*} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup W] [Module k W]
  [Module A W] (𝓦 : DGModule (Cdga.ofComm k A) W)

/-- The dg module with the opposite differential over an algebra in degree zero. -/
noncomputable def DGModule.negD : DGModule (Cdga.ofComm k A) W :=
  𝓦.over (Cdga.isOpposite_ofComm k A)

/-- The underlying graded module is not changed. -/
@[simp]
theorem DGModule.negD_toGrModule : 𝓦.negD.toGrModule = 𝓦.toGrModule := rfl

/-- The differential gets the opposite sign. -/
@[simp]
theorem DGModule.negD_d : 𝓦.negD.d = -𝓦.d := rfl

end Modules

namespace LInfAlgebroidCat

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
variable {X Y Z : LInfAlgebroidCat (Cdga.ofComm k A)}

/-- **The signed transport as a functor** from the category of `L∞`-algebroids over `A` to itself.
The underlying graded module is not changed, and the differential gets the opposite sign. -/
noncomputable def signedTransport :
    LInfAlgebroidCat (Cdga.ofComm k A) ⥤ LInfAlgebroidCat (Cdga.ofComm k A) :=
  signedTransportOver (Cdga.isOpposite_ofComm k A)

/-- The dg module of the transported object has the opposite differential. -/
@[simp]
theorem signedTransport_obj_dg (X : LInfAlgebroidCat (Cdga.ofComm k A)) :
    (signedTransport.obj X).dg = X.dg.negD := rfl

/-- The structure of the transported object is the signed transport of the given one. -/
@[simp]
theorem signedTransport_obj_str (X : LInfAlgebroidCat (Cdga.ofComm k A)) :
    (signedTransport.obj X).str = X.str.signedTransport := rfl

/-- On the morphisms the functor is the signed transport of `L∞`-morphisms. -/
@[simp]
theorem signedTransport_map (F : X ⟶ Y) : signedTransport.map F = LInfHom.signedTransport F := rfl

/-- The transport of an `L∞`-morphism is strict if and only if the given morphism is strict. -/
theorem isStrict_signedTransport_iff {F : X ⟶ Y} :
    IsStrict (signedTransport.map F) ↔ IsStrict F :=
  isStrict_signedTransportOver_iff _

/-- **The signed transport is an automorphism of the category** of `L∞`-algebroids over `A`, and it
is its own inverse. -/
theorem signedTransport_comp_signedTransport :
    signedTransport (k := k) (A := A) ⋙ signedTransport = 𝟭 _ :=
  signedTransportOver_comp_signedTransportOver _

/-- The signed transport as an equivalence of the category of `L∞`-algebroids over `A` with
itself. -/
noncomputable def signedTransportEquivalence :
    LInfAlgebroidCat (Cdga.ofComm k A) ≌ LInfAlgebroidCat (Cdga.ofComm k A) :=
  .mk signedTransport signedTransport (eqToIso signedTransport_comp_signedTransport.symm)
    (eqToIso signedTransport_comp_signedTransport)

/-- **The signed transport is isomorphic to the identity functor.** The isomorphism at `X` is
strict, and it multiplies the elements of degree `i` by `(-1) ^ (i + 1)`. -/
noncomputable def idIsoSignedTransport :
    𝟭 (LInfAlgebroidCat (Cdga.ofComm k A)) ≅ signedTransport :=
  NatIso.ofComponents (fun X ↦
    { hom := (isStrictHom_degreeSign X.str.toPreLInfAlgebroid).toLInfHom
      inv := (isStrictHom_degreeSign' X.str.toPreLInfAlgebroid).toLInfHom
      hom_inv_id := LInfHom.ext <| LinearMap.ext fun c ↦
        (LInfHom.toLInfHom_comp_F (isStrictHom_degreeSign' X.str.toPreLInfAlgebroid) _ c).trans
          (GrModule.degreeSign_degreeSign _)
      inv_hom_id := LInfHom.ext <| LinearMap.ext fun c ↦
        (LInfHom.toLInfHom_comp_F (isStrictHom_degreeSign X.str.toPreLInfAlgebroid) _ c).trans
          (GrModule.degreeSign_degreeSign _) })
    fun F ↦ (LInfHom.signedTransport_comp_degreeSign F).symm

end LInfAlgebroidCat

end HolFol
