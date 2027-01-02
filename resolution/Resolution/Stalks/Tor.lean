module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.Augment
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The kernel of a tensor product with an inclusion as a group Tor

Let `R` be a commutative ring and let `M` be a submodule of a projective `R`-module `F`.

* The groups `Torᵢ(X, N)` are additive and linear in `X`. So for an algebra `S` over `R` the groups
  `Torᵢ(S, N)` are modules over `S` (`torModule`). This structure extends the structure of a module
  over `R` (`isScalarTower_torModule`).
* The connecting map `Tor₁(X, F ⧸ M) → X ⊗ M` (`torConnecting`) is injective, its image is the
  kernel of `X ⊗ M → X ⊗ F`, and it is natural in `X`. This is the beginning of the long exact
  sequence of `0 → M → F → F ⧸ M → 0`.
* So for an algebra `S` the kernel of `S ⊗ M → S ⊗ F` and `Tor₁(S, F ⧸ M)` are isomorphic modules
  over `S` (`torEquivKer`).

The connecting map is computed with the projective resolution of `F ⧸ M` that consists of `F` and a
projective resolution of `M`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

universe u

namespace Resolution

variable {R : Type u} [CommRing R]

/-! ### The groups Tor as modules over the first variable -/

section Module

/-- The map of the groups `Tor` in the first variable, computed with a projective resolution. -/
private theorem tor_map_eq (i : ℕ) {X Y : ModuleCat.{u} R} (h : X ⟶ Y) {N : ModuleCat.{u} R}
    (P : ProjectiveResolution N) :
    ((Tor (ModuleCat R) i).map h).app N =
      (P.isoLeftDerivedObj ((tensoringLeft (ModuleCat R)).obj X) i).hom ≫
        HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex
          ((tensoringLeft (ModuleCat R)).map h) (ComplexShape.down ℕ)).app P.complex) i ≫
        (P.isoLeftDerivedObj ((tensoringLeft (ModuleCat R)).obj Y) i).inv :=
  P.leftDerived_app_eq ((tensoringLeft (ModuleCat R)).map h) i

private theorem mapHomologicalComplex_add {X Y : ModuleCat.{u} R} (f g : X ⟶ Y)
    (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    (NatTrans.mapHomologicalComplex ((tensoringLeft (ModuleCat R)).map (f + g))
      (ComplexShape.down ℕ)).app K =
    (NatTrans.mapHomologicalComplex ((tensoringLeft (ModuleCat R)).map f)
      (ComplexShape.down ℕ)).app K +
    (NatTrans.mapHomologicalComplex ((tensoringLeft (ModuleCat R)).map g)
      (ComplexShape.down ℕ)).app K :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ MonoidalPreadditive.add_whiskerRight f g

/-- The groups `Tor` are additive in the first variable. -/
theorem tor_map_add (i : ℕ) {X Y : ModuleCat.{u} R} (f g : X ⟶ Y) (N : ModuleCat.{u} R) :
    ((Tor (ModuleCat R) i).map (f + g)).app N =
      ((Tor (ModuleCat R) i).map f).app N + ((Tor (ModuleCat R) i).map g).app N := by
  let P := projectiveResolution N
  refine (tor_map_eq i _ P).trans
    (Eq.trans ?_ (congrArg₂ (· + ·) (tor_map_eq i f P) (tor_map_eq i g P)).symm)
  rw [mapHomologicalComplex_add, HomologicalComplex.homologyMap_add, Preadditive.add_comp,
    Preadditive.comp_add]
  rfl

private theorem shortComplexFunctor_map_smul {K L : ChainComplex (ModuleCat.{u} R) ℕ} (r : R)
    (φ : K ⟶ L) (i : ℕ) :
    (HomologicalComplex.shortComplexFunctor (ModuleCat R) (ComplexShape.down ℕ) i).map (r • φ) =
      r • (HomologicalComplex.shortComplexFunctor (ModuleCat R) (ComplexShape.down ℕ) i).map φ :=
  ShortComplex.Hom.ext rfl rfl rfl

private theorem homologyMap_smul {K L : ChainComplex (ModuleCat.{u} R) ℕ} (r : R) (φ : K ⟶ L)
    (i : ℕ) :
    HomologicalComplex.homologyMap (r • φ) i = r • HomologicalComplex.homologyMap φ i := by
  unfold HomologicalComplex.homologyMap
  rw [shortComplexFunctor_map_smul]
  exact ShortComplex.homologyMap_smul _ r

private theorem mapHomologicalComplex_smul {X Y : ModuleCat.{u} R} (r : R) (f : X ⟶ Y)
    (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    (NatTrans.mapHomologicalComplex ((tensoringLeft (ModuleCat R)).map (r • f))
      (ComplexShape.down ℕ)).app K =
    r • (NatTrans.mapHomologicalComplex ((tensoringLeft (ModuleCat R)).map f)
      (ComplexShape.down ℕ)).app K :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ MonoidalLinear.smul_whiskerRight r f _

/-- The groups `Tor` are linear in the first variable. -/
theorem tor_map_smul (i : ℕ) {X Y : ModuleCat.{u} R} (r : R) (f : X ⟶ Y) (N : ModuleCat.{u} R) :
    ((Tor (ModuleCat R) i).map (r • f)).app N = r • ((Tor (ModuleCat R) i).map f).app N := by
  let P := projectiveResolution N
  refine (tor_map_eq i _ P).trans (Eq.trans ?_ (congrArg (r • ·) (tor_map_eq i f P)).symm)
  rw [mapHomologicalComplex_smul, homologyMap_smul, Linear.smul_comp, Linear.comp_smul]
  rfl

variable (S : Type u) [CommRing S] [Algebra R S]

/-- The action of an algebra `S` over `R` on `Torᵢ(S, N)`: an element `a` of `S` acts by the map
that is induced by the multiplication with `a` on the first variable. -/
def torAction (i : ℕ) (N : ModuleCat.{u} R) :
    S →+* Module.End R (((Tor (ModuleCat R) i).obj (ModuleCat.of R S)).obj N) where
  toFun a := (((Tor (ModuleCat R) i).map (ModuleCat.ofHom (LinearMap.mulLeft R a))).app N).hom
  map_one' := by
    rw [LinearMap.mulLeft_one]
    exact congrArg (fun f : (Tor (ModuleCat R) i).obj (ModuleCat.of R S) ⟶
      (Tor (ModuleCat R) i).obj (ModuleCat.of R S) ↦ (f.app N).hom) ((Tor (ModuleCat R) i).map_id _)
  map_mul' a b := by
    rw [LinearMap.mulLeft_mul]
    exact congrArg (fun f : (Tor (ModuleCat R) i).obj (ModuleCat.of R S) ⟶
      (Tor (ModuleCat R) i).obj (ModuleCat.of R S) ↦ (f.app N).hom)
      ((Tor (ModuleCat R) i).map_comp (ModuleCat.ofHom (LinearMap.mulLeft R b))
        (ModuleCat.ofHom (LinearMap.mulLeft R a)))
  map_zero' := by
    rw [LinearMap.mulLeft_zero_eq_zero]
    have := tor_map_add i (0 : ModuleCat.of R S ⟶ ModuleCat.of R S) 0 N
    rw [add_zero, left_eq_add] at this
    exact congrArg ModuleCat.Hom.hom this
  map_add' a b := by
    refine Eq.trans ?_ (congrArg ModuleCat.Hom.hom (tor_map_add i
      (ModuleCat.ofHom (LinearMap.mulLeft R a)) (ModuleCat.ofHom (LinearMap.mulLeft R b)) N))
    congr 3
    exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ add_mul a b x)

/-- The groups `Torᵢ(S, N)` over `R` are modules over the algebra `S`. The element `a` of `S` acts
by the map that is induced by the multiplication with `a` on the first variable. -/
@[instance_reducible]
def torModule (i : ℕ) (N : ModuleCat.{u} R) :
    Module S (((Tor (ModuleCat R) i).obj (ModuleCat.of R S)).obj N) :=
  Module.compHom _ (torAction S i N)

/-- The structure of a module over `S` on `Torᵢ(S, N)` extends the structure of a module over
`R`. -/
theorem isScalarTower_torModule (i : ℕ) (N : ModuleCat.{u} R) :
    letI := torModule S i N
    IsScalarTower R S (((Tor (ModuleCat R) i).obj (ModuleCat.of R S)).obj N) := by
  let := torModule S i N
  refine ⟨fun r a t ↦ ?_⟩
  have mulLeft : ModuleCat.ofHom (LinearMap.mulLeft R (r • a)) =
      r • ModuleCat.ofHom (LinearMap.mulLeft R a) :=
    ModuleCat.hom_ext (LinearMap.ext fun b ↦ smul_mul_assoc r a b)
  change (((Tor (ModuleCat R) i).map (ModuleCat.ofHom (LinearMap.mulLeft R (r • a)))).app N).hom t =
    r • (((Tor (ModuleCat R) i).map (ModuleCat.ofHom (LinearMap.mulLeft R a))).app N).hom t
  rw [mulLeft, tor_map_smul]
  rfl

end Module

/-! ### The first homology of a chain complex

Let `p` be a cokernel of the differential `K₂ → K₁` of a chain complex `K` of modules, with values
in `T`. Then the first homology of `K` is the kernel of the induced map `T → K₀`. -/

section Complex

variable {K L : ChainComplex (ModuleCat.{u} R) ℕ} {T T' : ModuleCat.{u} R}

/-- The map on the first homology that is induced by a map `p` on `K₁` that vanishes on the
boundaries. -/
private def homologyTo (p : K.X 1 ⟶ T) (zero : K.d 2 1 ≫ p = 0) : K.homology 1 ⟶ T :=
  K.homologyι 1 ≫ K.descOpcycles p 2 (by simp) zero

private theorem homologyTo_injective {p : K.X 1 ⟶ T} (zero : K.d 2 1 ≫ p = 0)
    (ex : ∀ x, p.hom x = 0 → ∃ z, (K.d 2 1).hom z = x) :
    Function.Injective (homologyTo p zero).hom := by
  refine (injective_iff_map_eq_zero _).mpr fun t ht ↦ ?_
  refine (ModuleCat.mono_iff_injective (K.homologyι 1)).mp inferInstance ?_
  rw [map_zero]
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (K.pOpcycles 1)).mp inferInstance
    ((K.homologyι 1).hom t)
  have value : p.hom x = 0 := by
    have fac := congrArg (fun f ↦ f.hom x) (K.p_descOpcycles p 2 (by simp) zero)
    refine fac.symm.trans ?_
    change (K.descOpcycles p 2 _ zero).hom ((K.pOpcycles 1).hom x) = 0
    exact (congrArg _ hx).trans ht
  obtain ⟨z, rfl⟩ := ex x value
  exact hx.symm.trans (congrArg (fun f ↦ f.hom z) (K.d_pOpcycles 2 1))

private theorem range_homologyTo {p : K.X 1 ⟶ T} (zero : K.d 2 1 ≫ p = 0)
    (surj : Function.Surjective p.hom) {q : T ⟶ K.X 0} (fac : p ≫ q = K.d 1 0) :
    LinearMap.range (homologyTo p zero).hom = LinearMap.ker q.hom := by
  have desc : K.descOpcycles p 2 (by simp) zero ≫ q = K.fromOpcycles 1 0 := by
    rw [← cancel_epi (K.pOpcycles 1), HomologicalComplex.p_descOpcycles_assoc, fac,
      HomologicalComplex.p_fromOpcycles]
  ext u
  constructor
  · rintro ⟨t, rfl⟩
    have comp : homologyTo p zero ≫ q = 0 := by
      rw [homologyTo, Category.assoc, desc, K.homologyι_comp_fromOpcycles]
    exact congrArg (fun f ↦ f.hom t) comp
  · intro hu
    obtain ⟨x, rfl⟩ := surj u
    have cycle : (K.fromOpcycles 1 0).hom ((K.pOpcycles 1).hom x) = 0 := by
      refine (congrArg (fun f ↦ f.hom x) (K.p_fromOpcycles 1 0)).trans ?_
      exact (congrArg (fun f : K.X 1 ⟶ K.X 0 ↦ f.hom x) fac).symm.trans (LinearMap.mem_ker.mp hu)
    have exact := ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk _ _ (K.homologyι_comp_fromOpcycles 1 0)) (K.homologyIsKernel 1 0 (by simp))
    obtain ⟨t, ht⟩ := (ShortComplex.moduleCat_exact_iff _).mp exact _ cycle
    refine ⟨t, ?_⟩
    change (K.descOpcycles p 2 _ zero).hom ((K.homologyι 1).hom t) = p.hom x
    exact (congrArg _ ht).trans (congrArg (fun f ↦ f.hom x) (K.p_descOpcycles p 2 (by simp) zero))

private theorem homologyMap_homologyTo (φ : K ⟶ L) {p : K.X 1 ⟶ T} (zero : K.d 2 1 ≫ p = 0)
    {p' : L.X 1 ⟶ T'} (zero' : L.d 2 1 ≫ p' = 0) {g : T ⟶ T'} (comm : φ.f 1 ≫ p' = p ≫ g) :
    HomologicalComplex.homologyMap φ 1 ≫ homologyTo p' zero' = homologyTo p zero ≫ g := by
  rw [homologyTo, homologyTo, HomologicalComplex.homologyι_naturality_assoc, Category.assoc]
  congr 1
  rw [← cancel_epi (K.pOpcycles 1), HomologicalComplex.p_opcyclesMap_assoc,
    HomologicalComplex.p_descOpcycles, HomologicalComplex.p_descOpcycles_assoc, comm]

end Complex

/-! ### The projective resolution of a quotient -/

section Quotient

variable {F : Type u} [AddCommGroup F] [Module R F] (M : Submodule R F)
  (Q : ProjectiveResolution (ModuleCat.of R M))

/-- The surjection of a projective resolution onto the resolved module `M`. -/
private def cover : Q.complex.X 0 ⟶ ModuleCat.of R M := Q.π.f 0

private theorem cover_surjective : Function.Surjective (cover M Q).hom :=
  (ModuleCat.epi_iff_surjective (cover M Q)).mp (inferInstanceAs (Epi (Q.π.f 0)))

private theorem d_cover : Q.complex.d 1 0 ≫ cover M Q = 0 := Q.complex_d_comp_π_f_zero

private theorem exact_cover (v : Q.complex.X 0) (hv : (cover M Q).hom v = 0) :
    ∃ w, (Q.complex.d 1 0).hom w = v :=
  (ShortComplex.moduleCat_exact_iff _).mp Q.exact₀ v hv

/-- The complex `F ← Q₀ ← Q₁ ← ⋯` for a projective resolution `Q` of the submodule `M` of `F`. -/
private def quotientComplex : ChainComplex (ModuleCat.{u} R) ℕ :=
  Q.complex.augment (cover M Q ≫ ModuleCat.ofHom M.subtype) (by
    rw [← Category.assoc, d_cover, zero_comp])

/-- The complex `F ← Q₀ ← Q₁ ← ⋯` is a projective resolution of `F ⧸ M` if `F` is projective. -/
private def quotientResolution [Module.Projective R F] :
    ProjectiveResolution (ModuleCat.of R (F ⧸ M)) where
  complex := quotientComplex M Q
  projective n := by
    cases n with
    | zero => exact ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of R F)
    | succ n => exact Q.projective n
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨ModuleCat.ofHom M.mkQ, by
    refine ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
    exact (Submodule.Quotient.mk_eq_zero M).mpr ((cover M Q).hom v).2⟩
  quasiIso := ⟨fun n ↦ by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · refine ⟨(ShortComplex.moduleCat_exact_iff _).mpr fun v hv ↦ ?_,
          (ModuleCat.epi_iff_surjective _).mpr M.mkQ_surjective⟩
        obtain ⟨w, hw⟩ := cover_surjective M Q ⟨v, (Submodule.Quotient.mk_eq_zero M).mp hv⟩
        exact ⟨w, congrArg Subtype.val hw⟩
      · exact (quotientComplex M Q).shape 0 0 (by simp)
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
        HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
      cases n with
      | zero =>
        refine (ShortComplex.moduleCat_exact_iff _).mpr fun v hv ↦ ?_
        exact exact_cover M Q v (Subtype.ext hv)
      | succ n => exact Q.exact_succ n⟩

/-- The tensor product of a module `X` with the complex `F ← Q₀ ← Q₁ ← ⋯`. -/
private def tensorComplex (X : ModuleCat.{u} R) : ChainComplex (ModuleCat.{u} R) ℕ :=
  (((tensoringLeft (ModuleCat R)).obj X).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (quotientComplex M Q)

private theorem tensorComplex_d_cover (X : ModuleCat.{u} R) :
    (tensorComplex M Q X).d 2 1 ≫ X ◁ cover M Q = 0 := by
  change X ◁ Q.complex.d 1 0 ≫ X ◁ cover M Q = 0
  rw [← MonoidalCategory.whiskerLeft_comp, d_cover, MonoidalPreadditive.whiskerLeft_zero]

end Quotient

/-! ### The connecting map -/

section Connecting

variable {F : Type u} [AddCommGroup F] [Module R F] [Module.Projective R F] (M : Submodule R F)

/-- The connecting map `Tor₁(X, F ⧸ M) → X ⊗ M` for a submodule `M` of a projective module `F`. It
is computed with the resolution `F ← Q₀ ← Q₁ ← ⋯` of `F ⧸ M`, where `Q` is a projective resolution
of `M`: the class of a cycle in `X ⊗ Q₀` goes to the image of this cycle in `X ⊗ M`. With other
conventions the connecting map has the opposite sign. -/
@[no_expose] def torConnecting (X : ModuleCat.{u} R) :
    ((Tor (ModuleCat R) 1).obj X).obj (ModuleCat.of R (F ⧸ M)) ⟶ X ⊗ ModuleCat.of R M :=
  let Q := projectiveResolution (ModuleCat.of R M)
  ((quotientResolution M Q).isoLeftDerivedObj ((tensoringLeft (ModuleCat R)).obj X) 1).hom ≫
    homologyTo (K := tensorComplex M Q X) (X ◁ cover M Q) (tensorComplex_d_cover M Q X)

/-- The connecting map is injective, because `Tor₁(X, F) = 0`. -/
theorem torConnecting_injective (X : ModuleCat.{u} R) :
    Function.Injective (torConnecting M X).hom := by
  let Q := projectiveResolution (ModuleCat.of R M)
  have inj := homologyTo_injective (K := tensorComplex M Q X) (tensorComplex_d_cover M Q X) <| by
    have ex : Function.Exact (Q.complex.d 1 0).hom (cover M Q).hom := fun v ↦
      ⟨exact_cover M Q v, by
        rintro ⟨w, rfl⟩
        exact congrArg (fun f ↦ f.hom w) (d_cover M Q)⟩
    exact fun x hx ↦ (lTensor_exact X ex (cover_surjective M Q) x).mp hx
  exact inj.comp ((ModuleCat.mono_iff_injective ((quotientResolution M Q).isoLeftDerivedObj
    ((tensoringLeft (ModuleCat R)).obj X) 1).hom).mp inferInstance)

/-- The image of the connecting map is the kernel of the map `X ⊗ M → X ⊗ F` that is induced by the
inclusion of `M`. -/
theorem range_torConnecting (X : ModuleCat.{u} R) :
    LinearMap.range (torConnecting M X).hom = LinearMap.ker (M.subtype.lTensor X) := by
  let Q := projectiveResolution (ModuleCat.of R M)
  let e := (quotientResolution M Q).isoLeftDerivedObj ((tensoringLeft (ModuleCat R)).obj X) 1
  have range := range_homologyTo (K := tensorComplex M Q X) (tensorComplex_d_cover M Q X)
    (LinearMap.lTensor_surjective X (cover_surjective M Q)) (q := X ◁ ModuleCat.ofHom M.subtype)
    (MonoidalCategory.whiskerLeft_comp X _ _).symm
  refine Eq.trans ?_ range
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
    ((ModuleCat.epi_iff_surjective e.hom).mp inferInstance))

private theorem conjugate_comp {A A' B B' C C' : ModuleCat.{u} R} (e : A ≅ B) (e' : A' ≅ B')
    {h : B ⟶ B'} {k : B ⟶ C} {k' : B' ⟶ C'} {g : C ⟶ C'} (comm : h ≫ k' = k ≫ g) :
    (e.hom ≫ h ≫ e'.inv) ≫ e'.hom ≫ k' = (e.hom ≫ k) ≫ g := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, comm]

/-- The connecting map is natural in the first variable. -/
theorem torConnecting_naturality {X Y : ModuleCat.{u} R} (f : X ⟶ Y) :
    ((Tor (ModuleCat R) 1).map f).app (ModuleCat.of R (F ⧸ M)) ≫ torConnecting M Y =
      torConnecting M X ≫ f ▷ ModuleCat.of R M := by
  let Q := projectiveResolution (ModuleCat.of R M)
  have natural := homologyMap_homologyTo (K := tensorComplex M Q X) (L := tensorComplex M Q Y)
    ((NatTrans.mapHomologicalComplex ((tensoringLeft (ModuleCat R)).map f)
      (ComplexShape.down ℕ)).app (quotientComplex M Q)) (tensorComplex_d_cover M Q X)
    (tensorComplex_d_cover M Q Y) (g := f ▷ ModuleCat.of R M)
    (MonoidalCategory.whisker_exchange f (cover M Q)).symm
  rw [tor_map_eq 1 f (quotientResolution M Q)]
  exact conjugate_comp
    ((quotientResolution M Q).isoLeftDerivedObj ((tensoringLeft (ModuleCat R)).obj X) 1)
    ((quotientResolution M Q).isoLeftDerivedObj ((tensoringLeft (ModuleCat R)).obj Y) 1) natural

variable (S : Type u) [CommRing S] [Algebra R S]

/-- The connecting map for an algebra `S` is linear over `S`. -/
private theorem torConnecting_smul
    {κ : ((Tor (ModuleCat R) 1).obj (ModuleCat.of R S)).obj (ModuleCat.of R (F ⧸ M)) →ₗ[R]
      S ⊗[R] M} (hκ : κ = (torConnecting M (ModuleCat.of R S)).hom) (a : S)
    (t : ((Tor (ModuleCat R) 1).obj (ModuleCat.of R S)).obj (ModuleCat.of R (F ⧸ M))) :
    letI := torModule S 1 (ModuleCat.of R (F ⧸ M))
    κ (a • t) = a • κ t := by
  subst hκ
  have natural := congrArg (fun f ↦ f.hom t)
    (torConnecting_naturality M (ModuleCat.ofHom (LinearMap.mulLeft R a)))
  refine natural.trans ?_
  change (LinearMap.mulLeft R a).rTensor M ((torConnecting M (ModuleCat.of R S)).hom t) = _
  generalize (torConnecting M (ModuleCat.of R S)).hom t = u
  induction u using TensorProduct.inductionOn with
  | tmul b x => rfl
  | add u v hu hv =>
    rw [map_add, hu, hv]
    exact (smul_add a _ _).symm

/-- **The kernel of a tensor product with an inclusion.** Let `M` be a submodule of a projective
module `F` over `R`, and let `S` be an algebra over `R`. The connecting map is an isomorphism of
modules over `S` from `Tor₁(S, F ⧸ M)` to the kernel of the map `S ⊗ M → S ⊗ F`. -/
def torEquivKer :
    letI := torModule S 1 (ModuleCat.of R (F ⧸ M))
    ((Tor (ModuleCat R) 1).obj (ModuleCat.of R S)).obj (ModuleCat.of R (F ⧸ M)) ≃ₗ[S]
      LinearMap.ker (M.subtype.baseChange S) :=
  letI := torModule S 1 (ModuleCat.of R (F ⧸ M))
  let κ : ((Tor (ModuleCat R) 1).obj (ModuleCat.of R S)).obj (ModuleCat.of R (F ⧸ M)) →ₗ[S]
      S ⊗[R] M :=
    { toFun := (torConnecting M (ModuleCat.of R S)).hom
      map_add' := map_add _
      map_smul' := by exact torConnecting_smul M S rfl }
  have range : LinearMap.range (torConnecting M (ModuleCat.of R S)).hom =
    LinearMap.ker (M.subtype.lTensor S) := range_torConnecting M (ModuleCat.of R S)
  LinearEquiv.ofBijective (κ.codRestrict (LinearMap.ker (M.subtype.baseChange S))
      fun t ↦ range.le ⟨t, rfl⟩)
    ⟨fun t u h ↦ torConnecting_injective M (ModuleCat.of R S) (congrArg Subtype.val h), fun u ↦ by
      obtain ⟨t, ht⟩ := range.ge u.2
      exact ⟨t, Subtype.ext ht⟩⟩

/-- The isomorphism `torEquivKer` is given by the connecting map. -/
theorem coe_torEquivKer
    (t : ((Tor (ModuleCat R) 1).obj (ModuleCat.of R S)).obj (ModuleCat.of R (F ⧸ M))) :
    (torEquivKer M S t : S ⊗[R] M) = (torConnecting M (ModuleCat.of R S)).hom t :=
  rfl

end Connecting

end Resolution
