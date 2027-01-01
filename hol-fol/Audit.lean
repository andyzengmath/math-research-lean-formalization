import HolFol

/-!
Audit of the exported theorems. Run it with `lake env lean Audit.lean` after the build. It prints the
types and the axioms of the main theorems, spells out the main definitions, and fails if a
declaration of the library uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/

open HolFol DirectSum HolFol.GSym TensorProduct CategoryTheory Simplicial Opposite

universe u

-- the exported types
#check @acyclic_funModule
#check @exists_adapted_transfer
#check @exists_adapted_transfer_strict
#check @AdaptedResolution.isQuasiIso
#check @isContractibleKan_adapted_structures
#check @isContractibleKan_adapted_comparisons
#check @exists_adapted_comparison
#check @AdaptedResolution.exists_lInfAlgebroid
#check @AdaptedResolution.isContractibleKan_structSSet
#check @AdaptedResolution.isContractibleKan_homSSet
#check @AdaptedResolution.exists_comparison
#check @AdaptedResolution.relative_acyclicity
#check @DGLieAlgebroid.exists_isShift
#check @DGLieAlgebroid.IsShift.unique
#check @DGLieAlgebroid.IsShift.isStrictHom
#check @DGLieAlgebroid.IsShift.isStrictHom_of_injective_anchor
#check @IsStrictHom.of_injective_anchor
#check @isQuasiIso_cone
#check @isQuasiIso_cone_map
#check @isQuasiIso_cone_comparison
#check @exists_xy_transfer
#check @xyModel_zero_formulas
#check @exists_xyModel_transfer
#check @exists_xy_comparison
#check @isContractibleKan_xy_structures
#check @infinite_xy_structures
#check @structSSet_vertices
#check @homSSet_vertices
#check @PreLInfAlgebroid.ceD_cup
#check @LInfAlgebroid.ceD_ceD
#check @PreLInfAlgebroid.exists_lInfAlgebroid_iff
#check @PreLInfAlgebroid.eq_of_ceD_eq
#check @LInfHom.ceD_comp_expo
#check @LInfHom.cup_comp_expo
#check @exists_adaptedResolution
#check @LInfAlgebroid.exists_baseChange
#check @LInfAlgebroid.baseChange_unique
#check @AdaptedResolution.exists_baseChange
#check @AdaptedResolution.exact_lTensor
#check @AdaptedResolution.exists_enhanced_baseChange
#check @DGLieAlgebroid.dolbeault
#check @DGModule.isBaseChange_dolbeault
#check @LInfAlgebroid.strictAnchor_of_nonpos
#check @DGLieAlgebroid.IsShift.isStrictHom_of_anchor
#check @existsUnique_dolbeault
#check @exists_dolbeault_realization
#check @isContractibleKan_local_comparisons
#check @StrictTransfer.targetAlgebroid_formulas
#check @StrictTransfer.isQuasiIso_inc
#check @StrictTransfer.exists_retraction
#check @StrictTransfer.not_exists_isStrictHom
#check @LInfAlgebroidCat.exists_isResolution_ofComplex
#check @LInfAlgebroidCat.isDegreewiseFinite_ofComplex
#check @LInfAlgebroidCat.exists_isResolution
#check @LInfAlgebroidCat.IsResolution.isContractibleKan_mapSSet
#check @LInfAlgebroidCat.IsResolution.nonempty_hom
#check @LInfAlgebroidCat.nonempty_unique_simplex
#check @LInfAlgebroidCat.IsResolution.comp_augmentation
#check @LInfAlgebroidCat.toDerivations
#check @LInfAlgebroidCat.isTerminalOfDerivations
#check @LInfAlgebroidCat.exists_iso_mapPoly
#check @LInfHom.eq_of_injective_anchor
#check @LInfHom.ofInjectiveAnchor
#check @nonempty_homSSet_iso_mapSSet
#check @isContractibleKan_mapSSet
#check @LInfAlgebroidCat.IsWeakEquiv.exists_homotopyInverse
#check @LInfAlgebroidCat.isWeakEquiv_iff_exists_homotopyInverse
#check @LInfAlgebroidCat.WeaklyEquivalent.exists_homotopyEquiv
#check @LInfAlgebroidCat.IsResolution.exists_homotopyEquiv
#check @LInfAlgebroidCat.isWeakEquiv_augmentation
#check @ceCdga
#check @cePull
#check @cePull_ofCochain
#check @cePull_id
#check @cePull_comp
#check @LInfAlgebroidCat.kanComplex_mapSSet
#check @LInfAlgebroidCat.homotopic_iff_nonempty_edge
#check @kanComplex_sHom
#check @LInfAlgebroidCat.exists_projectiveReplacement
#check @isLocalization_toHomotopyCategory
#check @isLocalization_replacementFunctor
#check @localizationHomEquiv
#check @isLocalization_strictInclusion_comp
#check @homotopyCategoryEquivalence
#check @geometricHomotopyCategoryEquivalence
#check @strictLocalizationHomEquiv
#check @strictLocalizationHomEquiv_mk
#check @nonempty_iso_strictLocalization_iff
#check @exists_homotopyEquiv_of_iso_strictLocalization
#check @exists_cylinderEquiv_of_iso_strictLocalization
#check @LInfAlgebroidCat.existsUnique_cePull_eq
#check @ceTensor_bijective
#check @ceTensor_bijective_formCdga
#check @LInfAlgebroidCat.mapSSetIsoTensor
#check @LInfAlgebroidCat.mapPolyIsoTensor
#check @LInfAlgebroidCat.atWord_mapPolyIsoTensor
#check @LInfAlgebroidCat.nonempty_edge_iff_joinedByCylinder
#check @LInfAlgebroidCat.evalSimplex
#check @LInfAlgebroidCat.isoOfInjectiveAnchor
#check @LInfAlgebroidCat.cotensorConstIso
#check @LInfAlgebroidCat.cotensorConstCoverIso
#check @LInfAlgebroidCat.tensorHomEquivOfSubsingleton
#check @LInfAlgebroidCat.IsStrict.epi
#check @LInfAlgebroidCat.IsStrict.exists_comp_eq
#check @LInfAlgebroidCat.isTrivialFibration_iff_isConnectiveFibration
#check @LInfAlgebroidCat.constIsoMapSSet
#check @LInfAlgebroidCat.homotopic_iff_eq
#check @LInfAlgebroidCat.bijective_localization_map
#check @LInfAlgebroidCat.exists_unpointedCylinder
#check @LInfAlgebroidCat.localization_map_shear_iff
#check @LInfAlgebroid.existsUnique_q_anchor
#check @LInfAlgebroid.equivSymmetric
#check @LInfHom.existsUnique_expo_eq
#check @LInfHom.equivSymmetric
#check @LInfAlgebroid.existsUnique_q_anchor_of_higher
#check @LInfHom.existsUnique_expo_eq_of_higher
#check @LInfAlgebroidCat.signedTransportEquivalence
#check @LInfAlgebroidCat.signedTransport_comp_signedTransport
#check @LInfAlgebroidCat.isStrict_signedTransport_iff
#check @LInfAlgebroidCat.idIsoSignedTransport
#check @LInfAlgebroidCat.signedTransportOverEquivalence
#check @LInfAlgebroidCat.signedTransportOver_comp_signedTransportOver
#check @LInfAlgebroidCat.isStrict_signedTransportOver_iff

/-! ## The definitions, spelled out -/

section Definitions

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {W M : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

-- a graded-commutative dg algebra
example {i j : ℤ} {a b : A} (ha : a ∈ 𝓐.gr i) (hb : b ∈ 𝓐.gr j) :
    a * b = (i * j).negOnePow • (b * a) := 𝓐.comm ha hb
example {i : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) (b : A) :
    𝓐.d (a * b) = 𝓐.d a * b + i.negOnePow • (a * 𝓐.d b) := 𝓐.d_mul ha b

-- letters commute up to the Koszul sign
example (𝓦 : GrModule 𝓐 W) {i j : ℤ} {x y : W} (hx : x ∈ 𝓦.gr i) (hy : y ∈ 𝓦.gr j) :
    ι 𝓦.gr x * ι 𝓦.gr y = (i * j).negOnePow • (ι 𝓦.gr y * ι 𝓦.gr x) := ι_mul_ι hx hy

-- the Jacobi identities with one, two and three inputs
#check @LInfAlgebroid.jacobi₁
#check @LInfAlgebroid.jacobi₂
#check @LInfAlgebroid.jacobi₃

-- the Leibniz rule of the binary bracket: `q (a x, y) = (-1) ^ |a| a q (x, y) + (-1) ^ (|x| |y|) ρ(y)(a) x`
example {𝓦 : GrModule 𝓐 W} (s : LInfAlgebroid 𝓦) {i j l : ℤ} {a : A} {x y : W} (ha : a ∈ 𝓐.gr i)
    (hx : x ∈ 𝓦.gr j) (hy : y ∈ 𝓦.gr l) :
    s.q (ι 𝓦.gr (a • x) * ι 𝓦.gr y) =
      i.negOnePow • a • s.q (ι 𝓦.gr x * ι 𝓦.gr y) + (j * l).negOnePow • s.Q a (ι 𝓦.gr y) • x := by
  rw [s.leibniz ha hx, sg_apply (ι_mem_gr hy), map_units_smul]
  rcases Int.units_eq_one_or (j * l).negOnePow with h | h <;> simp [h]

-- a strict morphism: `p` has degree zero and commutes with all brackets and all anchors
example {𝓦 : GrModule 𝓐 W} {𝓜 : GrModule 𝓐 M} (s : PreLInfAlgebroid 𝓦) (t : PreLInfAlgebroid 𝓜)
    (p : W →ₗ[A] M) : IsStrictHom s t p ↔
      ∃ h : ∀ i, ∀ x ∈ 𝓦.gr i, p.restrictScalars k x ∈ 𝓜.gr i,
        (∀ c, p (s.q c) = t.q (GSym.map (p.restrictScalars k) h c)) ∧
        ∀ a c, s.Q a c = t.Q a (GSym.map (p.restrictScalars k) h c) :=
  ⟨fun h ↦ ⟨h.map_mem, h.map_q, h.map_Q⟩, fun ⟨h, h₁, h₂⟩ ↦ ⟨h, h₁, h₂⟩⟩

-- an `L∞`-morphism with one and two inputs
#check @LInfHom.map_q₁
#check @LInfHom.map_q₂

-- the shift
example {𝓦 : DGModule 𝓐 W} {i : ℤ} {x : W} : shift 𝓐 W x ∈ 𝓦.shift.gr i ↔ x ∈ 𝓦.gr (i + 1) :=
  𝓦.shift_mem
example {𝓦 : DGModule 𝓐 W} (x : W) : 𝓦.shift.d (shift 𝓐 W x) = -shift 𝓐 W (𝓦.d x) := rfl

-- a quasi-isomorphism: a map of complexes which is injective and surjective on cohomology
example (𝓦 : DGModule 𝓐 W) (𝓜 : DGModule 𝓐 M) (f : W →ₗ[k] M) : IsQuasiIso 𝓦 𝓜 f ↔
    (∀ i, ∀ x ∈ 𝓦.gr i, f x ∈ 𝓜.gr i) ∧ (∀ x, f (𝓦.d x) = 𝓜.d (f x)) ∧
      (∀ i, ∀ x ∈ 𝓦.gr i, 𝓦.d x = 0 → (∃ y ∈ 𝓜.gr (i - 1), 𝓜.d y = f x) →
        ∃ z ∈ 𝓦.gr (i - 1), 𝓦.d z = x) ∧
      ∀ i, ∀ y ∈ 𝓜.gr i, 𝓜.d y = 0 → ∃ x ∈ 𝓦.gr i, 𝓦.d x = 0 ∧
        ∃ z ∈ 𝓜.gr (i - 1), y = f x + 𝓜.d z :=
  ⟨fun h ↦ ⟨h.map_mem, h.map_d,
    fun i x hx hd ⟨y, hy, e⟩ ↦ h.injective i x hx hd y hy e.symm, h.surjective⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, fun i x hx hd y hy e ↦ h₃ i x hx hd ⟨y, hy, e.symm⟩, h₄⟩⟩

-- the Chevalley–Eilenberg differential: `(D φ) c = ∑ Q (φ c') c'' - (-1) ^ n φ (coder q c)`
#check @PreLInfAlgebroid.ceD_apply
#check @PreLInfAlgebroid.ceD_const
#check @cup_comp_letter_ι_mul_ι

-- the polynomial forms on a simplex: the differential of the linear function `u` is the form `du`
example (n : ℕ) (u : Fin n → k) :
    (formCdga k n).d (ι _ (u, 0)) = ι _ (0, u) := formCdga_d_ι ..

-- a strict morphism over a homomorphism of dg algebras
example {A' W' : Type*} [Ring A'] [Algebra k A'] {𝓐' : Cdga k A'} [AddCommGroup W'] [Module k W']
    [Module A' W'] (φ : CdgaHom 𝓐 𝓐') {𝓦 : GrModule 𝓐 W} {𝓦' : GrModule 𝓐' W'}
    (s : PreLInfAlgebroid 𝓦) (t : PreLInfAlgebroid 𝓦') (g : W →ₗ[k] W') :
    IsStrictHomOver φ s t g ↔ ∃ h : ∀ i, ∀ x ∈ 𝓦.gr i, g x ∈ 𝓦'.gr i,
      (∀ a x, g (a • x) = φ.toAlgHom a • g x) ∧ (∀ c, g (s.q c) = t.q (GSym.map g h c)) ∧
      ∀ a c, φ.toAlgHom (s.Q a c) = t.Q (φ.toAlgHom a) (GSym.map g h c) :=
  ⟨fun h ↦ ⟨h.map_mem, h.map_smul, h.map_q, h.map_Q⟩, fun ⟨h, h₁, h₂, h₃⟩ ↦ ⟨⟨h, h₁⟩, h₂, h₃⟩⟩

section Dolbeault

variable {O F E : Type*} [CommRing O] [Algebra k O] [Algebra O A] [IsScalarTower k O A]
variable [AddCommGroup F] [Module k F] [Module O F] [IsScalarTower k O F]
variable [AddCommGroup E] [Module k E] [Module O E] [IsScalarTower k O E]

-- the Dolbeault realization of a complex over `O`
example (h : 𝓐.IsClosedBase O) (𝓔 : DGModule (Cdga.ofComm k O) E) {i j : ℤ} {a : A}
    (ha : a ∈ 𝓐.gr i) {e : E} (he : e ∈ 𝓔.gr j) : a ⊗ₜ e ∈ (𝓔.dolbeault h).gr (i + j) ∧
      (𝓔.dolbeault h).d (a ⊗ₜ e) = 𝓐.d a ⊗ₜ e + i.negOnePow • (a ⊗ₜ 𝓔.d e) :=
  ⟨𝓔.tmul_mem_dolbeault h ha he, 𝓔.dolbeault_d_tmul h ha e⟩

-- the bracket and the anchor of Proposition 3.5
example (h : 𝓐.IsClosedBase O) {Λ : DGLieAlgebroid (DGModule.ofModule k O F)}
    (θ : Λ.FormAction 𝓐) {i j : ℤ} {α β : A} (hα : α ∈ 𝓐.gr i) (hβ : β ∈ 𝓐.gr j) (u v : F) :
    (Λ.dolbeault h θ).bracket (α ⊗ₜ u) (β ⊗ₜ v) = (α * β) ⊗ₜ Λ.bracket u v +
      (α * θ.act u β) ⊗ₜ v - (i * j).negOnePow • ((β * θ.act v α) ⊗ₜ u) :=
  Λ.dolbeault_bracket_tmul h θ hα hβ u v
example (h : 𝓐.IsClosedBase O) {Λ : DGLieAlgebroid (DGModule.ofModule k O F)}
    (θ : Λ.FormAction 𝓐) (α γ : A) (u : F) :
    (Λ.dolbeault h θ).anchor (α ⊗ₜ u) γ = α * θ.act u γ := rfl

end Dolbeault

end Definitions

section Resolutions

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]

-- a geometric resolution of a module of derivations
example (X : LInfAlgebroidCat (Cdga.ofComm k A)) (𝔣 : Submodule A (Derivation k A A)) :
    X.IsResolution 𝔣 ↔ Module.Projective A X.carrier ∧ (∀ i, 0 ≤ i → X.dg.gr i = ⊥) ∧
      LinearMap.range X.str.anchor = 𝔣 ∧
      ∀ x, X.dg.d x = 0 → X.str.anchor x = 0 → ∃ y, X.dg.d y = x :=
  ⟨fun h ↦ ⟨h.projective, h.gr_eq_bot, h.range_anchor, h.exact⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

-- the morphisms of the category, and the simplices of the mapping spaces
example (X Y : LInfAlgebroidCat (Cdga.ofComm k A)) :
    (X ⟶ Y) = LInfHom X.str.toPreLInfAlgebroid Y.str.toPreLInfAlgebroid := rfl
example (X Y : LInfAlgebroidCat (Cdga.ofComm k A)) (n : ℕ) :
    (mapSSet X.str_ι Y.str_ι).obj (op ⦋n⦌) =
      LInfHom (X.str.tensor (formCdga k n) X.str_ι).toPreLInfAlgebroid
        (Y.str.tensor (formCdga k n) Y.str_ι).toPreLInfAlgebroid := rfl

-- a connective `L∞`-algebroid lies in negative degrees
example (X : LInfAlgebroidCat (Cdga.ofComm k A)) :
    X.IsConnective ↔ ∀ i, 0 ≤ i → X.dg.gr i = ⊥ := .rfl

-- a weak equivalence: the first Taylor coefficient is a quasi-isomorphism
example (X Y : LInfAlgebroidCat (Cdga.ofComm k A)) (F : X ⟶ Y) :
    LInfAlgebroidCat.IsWeakEquiv F ↔ IsQuasiIso X.dg Y.dg (LInfHom.F F ∘ₗ ι X.dg.gr) := .rfl

-- homotopic morphisms: the equivalence relation generated by the edges of the mapping space. An edge
-- is a morphism over the polynomial forms on the interval with the given values at the end points
example (X Y : LInfAlgebroidCat (Cdga.ofComm k A)) (F G : X ⟶ Y) :
    LInfAlgebroidCat.Homotopic F G ↔ Relation.EqvGen (fun F G : X ⟶ Y ↦
      Nonempty (SSet.Edge (SimplicialCategory.homEquiv' X Y F)
        (SimplicialCategory.homEquiv' X Y G))) F G := .rfl
#check @LInfAlgebroidCat.nonempty_edge_iff

-- a zigzag of weak equivalences between connective `L∞`-algebroids
example (Z Z' : {Z : LInfAlgebroidCat (Cdga.ofComm k A) // Z.IsConnective}) :
    LInfAlgebroidCat.WeaklyEquivalent Z Z' ↔ Relation.EqvGen
      (fun Z Z' : {Z : LInfAlgebroidCat (Cdga.ofComm k A) // Z.IsConnective} ↦
        ∃ F : Z.1 ⟶ Z'.1, LInfAlgebroidCat.IsWeakEquiv F) Z Z' := .rfl

-- the differential of the algebra of cochains is the Chevalley–Eilenberg differential
#check @ceCdga_d_ofCochain
#check @ceCdga_d_constCochain

-- the morphisms of the category `StrictAlgebroid`: linear maps that commute with the brackets and the anchors
#check @strictHomEquiv
example {X Y : ConnectiveAlgebroid k A} (F : X ⟶ Y) : strictMorphisms k A F ↔
    ∃ (p : X.obj.carrier →ₗ[A] Y.obj.carrier)
      (hp : IsStrictHom X.obj.str.toPreLInfAlgebroid Y.obj.str.toPreLInfAlgebroid p),
      hp.toLInfHom = F.hom := .rfl

-- the quasi-isomorphisms of this category
example {X Y : StrictAlgebroid k A} (f : X ⟶ Y) : strictWeakEquivalences k A f ↔
    IsQuasiIso X.obj.obj.dg Y.obj.obj.dg ((strictHomEquiv X Y f).1.restrictScalars k) := .rfl

-- the objects of the homotopy category have projective modules, and its morphisms are the homotopy classes
example (X : ConnectiveAlgebroid k A) :
    isProjective k A X ↔ Module.Projective A X.obj.carrier := .rfl
example {X Y : ProjectiveAlgebroid k A} (F G : X ⟶ Y) :
    (toHomotopyCategory k A).map F = (toHomotopyCategory k A).map G ↔
      LInfAlgebroidCat.Homotopic F.hom.hom G.hom.hom := toHomotopyCategory_map_eq_iff F G

-- the homogeneous parts are finitely generated modules
example (X : LInfAlgebroidCat (Cdga.ofComm k A)) :
    X.IsDegreewiseFinite ↔ ∀ n, (X.dg.baseGr n).FG := .rfl

-- the laws of symmetric brackets `q` with an anchor `ρ` on a module over an algebra in degree zero
section
variable {A W : Type} [CommRing A] [Algebra ℚ A] [AddCommGroup W] [Module ℚ W] [Module A W] [IsScalarTower ℚ A W]
  {𝓦 : GrModule (Cdga.ofComm ℚ A) W}
example {q : GSym 𝓦.gr →ₗ[ℚ] W} {ρ : W →ₗ[A] Derivation ℚ A A} (h : SymmetricAlgebroidLaw q ρ) :
    (∀ c, coder q (coder q c) = 0) ∧
      (∀ x, ρ (q (ι 𝓦.gr x)) = 0) ∧
      (∀ x y, ρ (q (ι 𝓦.gr x * ι 𝓦.gr y)) = ⁅ρ x, ρ y⁆) ∧
      (∀ (a : A) (x y : W), q (ι 𝓦.gr x * ι 𝓦.gr (a • y)) =
        a • q (ι 𝓦.gr x * ι 𝓦.gr y) + ρ x a • y) :=
  ⟨h.coder_coder, h.anchor_q_ι, h.anchor_bracket, h.bracket_smul⟩
end

-- a pointed polynomial cylinder: a homomorphism from the cochains on `Y` to `Ω(Δ¹) ⊗ (cochains on X)`
-- which is the identity on `A`, respects the values on the empty word, and has the given end points
example {X Y : LInfAlgebroidCat (Cdga.ofComm k A)} (F G : X ⟶ Y) :
    LInfAlgebroidCat.JoinedByCylinder F G ↔
      ∃ H : CdgaHom (ceCdga Y.str) ((formCdga k 1).tensor (ceCdga X.str)),
        (∀ a, H.toAlgHom ((ceFunctions Y.str).toAlgHom a) =
          tm (formCdga k 1) (ceCdga X.str) 1 ((ceFunctions X.str).toAlgHom a)) ∧
        (CdgaHom.lTensor (formCdga k 1) (ceAug X.str)).comp H =
          (inclA (formCdga k 1) (Cdga.ofComm k A)).comp (ceAug Y.str) ∧
        (evalHom (formVertex k 1 0) (ceCdga X.str)).comp H = cePull F ∧
        (evalHom (formVertex k 1 1) (ceCdga X.str)).comp H = cePull G := .rfl

end Resolutions

-- the property proved for the two simplicial sets
example (X : SSet.{u}) : IsContractibleKan X ↔
    ∀ (n : ℕ) (β : (∂Δ[n] : SSet.{u}) ⟶ X), ∃ σ : Δ[n] ⟶ X, ∂Δ[n].ι ≫ σ = β := Iff.rfl

-- for `n = 0` it says that the simplicial set has a vertex
example (X : SSet.{u}) (h : IsContractibleKan X) : Nonempty (X _⦋0⦌) := by
  have hE (U) : IsEmpty ((∂Δ[0] : SSet.{u}).obj U) := by
    rw [SSet.boundary_zero]
    exact ⟨fun x ↦ x.2.elim⟩
  obtain ⟨σ, -⟩ := h 0
    { app := fun U ↦ ↾fun x ↦ ((hE U).false x).elim
      naturality := fun U V f ↦ by ext x; exact ((hE U).false x).elim }
  exact ⟨σ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)⟩

#print axioms acyclic_funModule
#print axioms exists_adapted_transfer
#print axioms exists_adapted_transfer_strict
#print axioms AdaptedResolution.isQuasiIso
#print axioms isContractibleKan_adapted_structures
#print axioms isContractibleKan_adapted_comparisons
#print axioms exists_adapted_comparison
#print axioms AdaptedResolution.relative_acyclicity
#print axioms DGLieAlgebroid.IsShift.unique
#print axioms DGLieAlgebroid.IsShift.isStrictHom_of_injective_anchor
#print axioms IsStrictHom.of_injective_anchor
#print axioms isQuasiIso_cone
#print axioms isQuasiIso_cone_map
#print axioms isQuasiIso_cone_comparison
#print axioms exists_xy_transfer
#print axioms exists_xyModel_transfer
#print axioms exists_xy_comparison
#print axioms infinite_xy_structures
#print axioms structSSet_vertices
#print axioms homSSet_vertices
#print axioms PreLInfAlgebroid.ceD_cup
#print axioms PreLInfAlgebroid.exists_lInfAlgebroid_iff
#print axioms LInfHom.ceD_comp_expo
#print axioms exists_adaptedResolution
#print axioms LInfAlgebroid.exists_baseChange
#print axioms LInfAlgebroid.baseChange_unique
#print axioms AdaptedResolution.exists_enhanced_baseChange
#print axioms DGLieAlgebroid.dolbeault
#print axioms DGLieAlgebroid.IsShift.isStrictHom_of_anchor
#print axioms existsUnique_dolbeault
#print axioms exists_dolbeault_realization
#print axioms isContractibleKan_local_comparisons
#print axioms StrictTransfer.not_exists_isStrictHom
#print axioms LInfAlgebroidCat.exists_isResolution_ofComplex
#print axioms LInfAlgebroidCat.exists_isResolution
#print axioms LInfAlgebroidCat.IsResolution.isContractibleKan_mapSSet
#print axioms LInfAlgebroidCat.nonempty_unique_simplex
#print axioms LInfAlgebroidCat.IsResolution.comp_augmentation
#print axioms LInfAlgebroidCat.isTerminalOfDerivations
#print axioms LInfAlgebroidCat.exists_iso_mapPoly
#print axioms LInfHom.eq_of_injective_anchor
#print axioms isContractibleKan_mapSSet
#print axioms LInfAlgebroidCat.isWeakEquiv_iff_exists_homotopyInverse
#print axioms LInfAlgebroidCat.WeaklyEquivalent.exists_homotopyEquiv
#print axioms LInfAlgebroidCat.IsResolution.exists_homotopyEquiv
#print axioms ceCdga
#print axioms cePull_comp
#print axioms kanComplex_sHom
#print axioms LInfAlgebroidCat.exists_projectiveReplacement
#print axioms isLocalization_replacementFunctor
#print axioms isLocalization_strictInclusion_comp
#print axioms homotopyCategoryEquivalence
#print axioms geometricHomotopyCategoryEquivalence
#print axioms exists_cylinderEquiv_of_iso_strictLocalization
#print axioms LInfAlgebroidCat.existsUnique_cePull_eq
#print axioms LInfAlgebroidCat.mapPolyIsoTensor
#print axioms LInfAlgebroidCat.nonempty_edge_iff_joinedByCylinder
#print axioms LInfAlgebroidCat.evalSimplex
#print axioms LInfAlgebroidCat.cotensorConstIso
#print axioms LInfAlgebroidCat.constIsoMapSSet
#print axioms LInfAlgebroidCat.bijective_localization_map
#print axioms LInfAlgebroidCat.exists_unpointedCylinder
#print axioms LInfAlgebroid.existsUnique_q_anchor
#print axioms LInfHom.existsUnique_expo_eq
#print axioms LInfAlgebroidCat.signedTransportEquivalence
#print axioms LInfAlgebroidCat.idIsoSignedTransport
#print axioms LInfAlgebroidCat.signedTransportOverEquivalence

open Lean Elab Command in
/- Axioms of every declaration of every module of the library. -/
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut n : Nat := 0
  let mut axs : Array Name := #[]
  for (c, _) in env.constants.map₁ do
    if let some i := env.getModuleIdxFor? c then
      if (`HolFol).isPrefixOf mods[i.toNat]! then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless axs.contains a do axs := axs.push a
  for a in axs do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "the library uses the axiom {a}"
  let k : Nat := (mods.filter (`HolFol).isPrefixOf).size
  logInfo m!"{k} modules, {n} declarations, axioms used: {axs}"
