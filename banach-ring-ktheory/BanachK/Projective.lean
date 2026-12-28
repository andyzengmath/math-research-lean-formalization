module

public import BanachK.KZero
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.Finiteness.Prod

/-!
# Idempotent matrices and finitely generated projective modules

For an idempotent matrix `p` of size `n` over `R`, the rows `v ᵥ* p` form a finitely generated
projective left `R`-module `rowModule p`. Every finitely generated projective module is of this form
(`exists_linearEquiv_rowModule`), two such modules are isomorphic exactly when the idempotents are
equivalent (`idemEquiv_iff_nonempty_linearEquiv`), and block sums give direct sums
(`nonempty_linearEquiv_rowModule_fromBlocks`).

So `KZero R` is the Grothendieck group of finitely generated projective left `R`-modules. This is
stated as a universal property: `KZero.ofModule P` is the class of `P`, and every invariant of
finitely generated projective modules with values in an abelian group which is additive on direct
sums factors uniquely through it (`KZero.existsUnique_lift`).

Right modules give the same group, which is not proved here. If `p = u * v` and `q = v * u` are
idempotent, then multiplication by `v` and by `u` gives inverse isomorphisms between the right
modules `p Rᵐ` and `q Rⁿ`, and every isomorphism between them is of this form.
-/

@[expose] public section

namespace BanachK

open Matrix

universe u

variable {R : Type u} [Ring R] {m n : Type*} [Fintype m] [Fintype n]

/-- The left module of all `v ᵥ* p`, for a square matrix `p`. -/
def rowModule (p : Matrix n n R) : Submodule R (n → R) := LinearMap.range p.vecMulLinear

/-- For an idempotent matrix `p`, the elements of `rowModule p` are the vectors fixed by `p`. -/
theorem mem_rowModule_iff {p : Matrix n n R} (hp : IsIdempotentElem p) {x : n → R} :
    x ∈ rowModule p ↔ x ᵥ* p = x := by
  refine ⟨?_, fun h ↦ ⟨x, h⟩⟩
  rintro ⟨v, rfl⟩
  rw [vecMulLinear_apply, vecMul_vecMul, hp.eq]

instance (p : Matrix n n R) : Module.Finite R (rowModule p) := Module.Finite.range _

/-- The map `v ↦ v ᵥ* p` from the free module onto `rowModule p`. It is a projection when `p` is
idempotent. -/
def rowProj (p : Matrix n n R) : (n → R) →ₗ[R] rowModule p := p.vecMulLinear.rangeRestrict

theorem coe_rowProj_apply (p : Matrix n n R) (v : n → R) : (rowProj p v : n → R) = v ᵥ* p := rfl

theorem rowProj_coe {p : Matrix n n R} (hp : IsIdempotentElem p) (x : rowModule p) :
    rowProj p x = x :=
  Subtype.ext ((mem_rowModule_iff hp).1 x.property)

theorem projective_rowModule {p : Matrix n n R} (hp : IsIdempotentElem p) :
    Module.Projective R (rowModule p) :=
  .of_split (rowModule p).subtype (rowProj p) (LinearMap.ext (rowProj_coe hp))

/-- Idempotent matrices are equivalent exactly when their modules are isomorphic. -/
theorem idemEquiv_iff_nonempty_linearEquiv {p : Matrix m m R} {q : Matrix n n R}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    IdemEquiv p q ↔ Nonempty (rowModule p ≃ₗ[R] rowModule q) := by
  constructor
  · intro h
    obtain ⟨u, v, huv, hvu, -, huq, -, hvp⟩ := h.exists_normalized hp hq
    have hu (x : m → R) (_ : x ∈ rowModule p) : u.vecMulLinear x ∈ rowModule q := by
      rw [mem_rowModule_iff hq, vecMulLinear_apply, vecMul_vecMul, huq]
    have hv (x : n → R) (_ : x ∈ rowModule q) : v.vecMulLinear x ∈ rowModule p := by
      rw [mem_rowModule_iff hp, vecMulLinear_apply, vecMul_vecMul, hvp]
    refine ⟨.ofLinearMap (u.vecMulLinear.restrict hu) (v.vecMulLinear.restrict hv) ?_ ?_⟩
    · refine LinearMap.ext fun x ↦ Subtype.ext ?_
      change (x : n → R) ᵥ* v ᵥ* u = x
      rw [vecMul_vecMul, hvu, (mem_rowModule_iff hq).1 x.property]
    · refine LinearMap.ext fun x ↦ Subtype.ext ?_
      change (x : m → R) ᵥ* u ᵥ* v = x
      rw [vecMul_vecMul, huv, (mem_rowModule_iff hp).1 x.property]
  · rintro ⟨e⟩
    classical
    let f : (m → R) →ₗ[R] n → R := (rowModule q).subtype ∘ₗ e.toLinearMap ∘ₗ rowProj p
    let g : (n → R) →ₗ[R] m → R := (rowModule p).subtype ∘ₗ e.symm.toLinearMap ∘ₗ rowProj q
    have hgf : g ∘ₗ f = p.toLinearMapRight' := by
      refine LinearMap.ext fun x ↦ ?_
      change (e.symm (rowProj q (e (rowProj p x))) : m → R) = x ᵥ* p
      rw [rowProj_coe hq, e.symm_apply_apply, coe_rowProj_apply]
    have hfg : f ∘ₗ g = q.toLinearMapRight' := by
      refine LinearMap.ext fun x ↦ ?_
      change (e (rowProj p (e.symm (rowProj q x))) : n → R) = x ᵥ* q
      rw [rowProj_coe hp, e.apply_symm_apply, coe_rowProj_apply]
    refine ⟨f.toMatrixRight', g.toMatrixRight', ?_, ?_⟩
    · rw [← LinearMap.toMatrixRight'_comp, hgf]
      exact LinearMap.toMatrixRight'.apply_symm_apply p
    · rw [← LinearMap.toMatrixRight'_comp, hfg]
      exact LinearMap.toMatrixRight'.apply_symm_apply q

/-- Every finitely generated projective module is given by an idempotent matrix. -/
theorem exists_linearEquiv_rowModule (P : Type*) [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] :
    ∃ (n : ℕ) (p : Matrix (Fin n) (Fin n) R), IsIdempotentElem p ∧
      Nonempty (P ≃ₗ[R] rowModule p) := by
  obtain ⟨n, f, g, hf, hg, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R P
  have hp : (g ∘ₗ f).toMatrixRight'.vecMulLinear = g ∘ₗ f :=
    LinearMap.toMatrixRight'.symm_apply_apply (g ∘ₗ f)
  refine ⟨n, (g ∘ₗ f).toMatrixRight', ?_, ⟨(LinearEquiv.ofInjective g hg).trans (.ofEq _ _ ?_)⟩⟩
  · rw [IsIdempotentElem, ← LinearMap.toMatrixRight'_comp, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc f, hfg, LinearMap.id_comp]
  · rw [rowModule, hp, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hf)]

/-- Block sums of matrices correspond to direct sums of modules. -/
theorem nonempty_linearEquiv_rowModule_fromBlocks (p : Matrix m m R) (q : Matrix n n R) :
    Nonempty (rowModule (fromBlocks p 0 0 q) ≃ₗ[R] rowModule p × rowModule q) := by
  let e := LinearEquiv.sumArrowLequivProdArrow m n R R
  have h : e.toLinearMap ∘ₗ (fromBlocks p 0 0 q).vecMulLinear =
      (p.vecMulLinear.prodMap q.vecMulLinear) ∘ₗ e.toLinearMap := by
    refine LinearMap.ext fun v ↦ Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      simp [e, vecMul_fromBlocks] <;> rfl
  refine ⟨(e.ofSubmodules _ _ ?_).trans (Submodule.prodEquiv _ _)⟩
  rw [rowModule, ← LinearMap.range_comp, h, LinearMap.range_comp_of_range_eq_top _ e.range,
    LinearMap.range_prodMap]
  rfl

namespace KZero

/-- The class in `K₀(R)` of a finitely generated projective module. -/
noncomputable def ofModule (P : Type*) [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] : KZero R :=
  cls (exists_linearEquiv_rowModule (R := R) P).choose_spec.choose
    (exists_linearEquiv_rowModule (R := R) P).choose_spec.choose_spec.1

/-- The class of a module given by an idempotent matrix with an arbitrary finite index type is the
class of the matrix. -/
theorem ofModule_eq_cls {P : Type*} [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] {p : Matrix n n R} (hp : IsIdempotentElem p)
    (e : P ≃ₗ[R] rowModule p) : ofModule P = cls p hp := by
  have h := (exists_linearEquiv_rowModule (R := R) P).choose_spec.choose_spec
  exact cls_eq_of_equiv _ _
    ((idemEquiv_iff_nonempty_linearEquiv h.1 hp).2 ⟨h.2.some.symm.trans e⟩)

theorem ofModule_congr {P Q : Type*} [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] [AddCommGroup Q] [Module R Q] [Module.Finite R Q]
    [Module.Projective R Q] (e : P ≃ₗ[R] Q) : (ofModule P : KZero R) = ofModule Q := by
  obtain ⟨n, q, hq, ⟨f⟩⟩ := exists_linearEquiv_rowModule (R := R) Q
  rw [ofModule_eq_cls hq (e.trans f), ofModule_eq_cls hq f]

theorem ofModule_prod (P Q : Type*) [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] [AddCommGroup Q] [Module R Q] [Module.Finite R Q]
    [Module.Projective R Q] : (ofModule (P × Q) : KZero R) = ofModule P + ofModule Q := by
  obtain ⟨m, p, hp, ⟨e⟩⟩ := exists_linearEquiv_rowModule (R := R) P
  obtain ⟨n, q, hq, ⟨f⟩⟩ := exists_linearEquiv_rowModule (R := R) Q
  obtain ⟨g⟩ := nonempty_linearEquiv_rowModule_fromBlocks p q
  rw [ofModule_eq_cls hp e, ofModule_eq_cls hq f, cls_add_cls]
  exact ofModule_eq_cls _ ((LinearEquiv.prodCongr e f).trans g.symm)

/-- **`K₀(R)` is the Grothendieck group of finitely generated projective modules.** An invariant `χ`
of these modules which is additive on direct sums and takes equal values on isomorphic modules
factors uniquely through the class in `K₀(R)`. -/
theorem existsUnique_lift {G : Type*} [AddCommGroup G]
    (χ : ∀ (P : Type u) [AddCommGroup P] [Module R P], G)
    (hiso : ∀ (P Q : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P]
      [Module.Projective R P] [AddCommGroup Q] [Module R Q] [Module.Finite R Q]
      [Module.Projective R Q], (P ≃ₗ[R] Q) → χ P = χ Q)
    (hadd : ∀ (P Q : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P]
      [Module.Projective R P] [AddCommGroup Q] [Module R Q] [Module.Finite R Q]
      [Module.Projective R Q], χ (P × Q) = χ P + χ Q) :
    ∃! φ : KZero R →+ G, ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P]
      [Module.Projective R P], φ (ofModule P) = χ P := by
  have hχ {m n : Type} [Fintype m] [Fintype n] {p : Matrix m m R} {q : Matrix n n R}
      (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (h : IdemEquiv p q) :
      χ (rowModule p) = χ (rowModule q) := by
    have := projective_rowModule hp
    have := projective_rowModule hq
    exact hiso _ _ ((idemEquiv_iff_nonempty_linearEquiv hp hq).1 h).some
  let f : ProjClass R → G := Quotient.lift (fun p : IdemMatrix R ↦ χ (rowModule p.mat))
    fun p q h ↦ hχ p.idem q.idem h
  have hf {n : Type} [Fintype n] (p : Matrix n n R) (hp : IsIdempotentElem p) :
      f (ProjClass.mk p hp) = χ (rowModule p) :=
    hχ (isIdempotentElem_submatrix hp _) hp (IdemEquiv.submatrix hp _).symm
  have hfadd (x y : ProjClass R) : f (x + y) = f x + f y := by
    induction x using ProjClass.ind with | h _ p hp
    induction y using ProjClass.ind with | h _ q hq
    have := projective_rowModule hp
    have := projective_rowModule hq
    have := projective_rowModule (isIdempotentElem_fromBlocks hp hq)
    rw [ProjClass.mk_add_mk, hf, hf, hf, ← hadd]
    exact hiso _ _ (nonempty_linearEquiv_rowModule_fromBlocks p q).some
  let F : ProjClass R →+ G :=
    { toFun := f
      map_zero' := by simpa using hfadd 0 0
      map_add' := hfadd }
  have hF {k : ℕ} (p : Matrix (Fin k) (Fin k) R) (hp : IsIdempotentElem p) :
      Algebra.GrothendieckAddGroup.lift F (cls p hp) = χ (rowModule p) :=
    (AddSubmonoid.LocalizationMap.lift_eq _ _ _).trans (hf p hp)
  refine ⟨Algebra.GrothendieckAddGroup.lift F, fun P _ _ _ _ ↦ ?_, fun φ hφ ↦ ?_⟩
  · obtain ⟨n, p, hp, ⟨e⟩⟩ := exists_linearEquiv_rowModule (R := R) P
    have := projective_rowModule hp
    rw [ofModule_eq_cls hp e, hF p hp]
    exact hiso _ _ e.symm
  · refine Algebra.GrothendieckAddGroup.lift.symm_apply_eq.1 (AddMonoidHom.ext fun x ↦ ?_)
    induction x using ProjClass.ind with | h _ p hp
    have := projective_rowModule hp
    change φ (cls p hp) = f (ProjClass.mk p hp)
    rw [hf, ← hφ (rowModule p), ofModule_eq_cls hp (.refl R _)]

end KZero

end BanachK
