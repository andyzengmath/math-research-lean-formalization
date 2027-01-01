module

public import HolFol.ChevalleyEilenberg
public import HolFol.Composition
public import HolFol.Concentrated
public import HolFol.Cylinder
public import Mathlib.Algebra.DirectSum.Algebra
import HolFol.Derivations

/-!
# The Chevalley–Eilenberg algebra as a commutative dg algebra

Let `𝓐` be a commutative dg algebra, and let `s` be an `L∞`-algebroid on the graded module `𝓦` over
`𝓐`. We collect the cochains on `𝓦` in one commutative dg algebra `HolFol.ceCdga s`, so that all
notions for dg algebras apply to it: homomorphisms (`HolFol.CdgaHom`), functions
(`HolFol.Cdga.Functions`) and cylinders (`HolFol.Cdga.Cylinder`).

**Cochains.** A cochain of degree `n` is a linear map `φ` from the words of `𝓦` to `A` which is
homogeneous of degree `n` and multilinear over `𝓐` (`HolFol.cochains 𝓦 n`). It is a family of maps,
one for each number of letters, which are graded symmetric, and which are multilinear over `𝓐` up to
the Koszul signs. In a fixed degree infinitely many of these maps can be nonzero, for example if `𝓦`
has letters of degree zero. So the cochains of degree `n` form a product over the number of letters,
and not a direct sum. The Chevalley–Eilenberg algebra `HolFol.CEAlg 𝓦` is the direct sum of the
modules `HolFol.cochains 𝓦 n` over all degrees `n`: its elements are the finite sums of cochains of
fixed degree. The element which is given by a cochain `φ` of degree `n` is
`HolFol.CEAlg.ofCochain n φ`.

**Product and differential.** The product of cochains `φ` of degree `n` and `ψ` of degree `m` is
`cup m φ ψ`, and the differential of `φ` is `s.ceD n φ`; see `HolFol.ChevalleyEilenberg` for the
formulas. The signs in these formulas depend on the degrees. So the product and the differential are
defined for cochains of fixed degree, and they extend to `HolFol.CEAlg 𝓦` in a unique way.

* `HolFol.CEAlg 𝓦` is an algebra over `k`. The theorem `HolFol.CEAlg.ofCochain_mul_ofCochain`
  describes its product, and its unit is the constant cochain `1` (`HolFol.CEAlg.one_def`).
* `HolFol.ceCdga s` is the dg algebra. The theorems `HolFol.mem_ceCdga_gr` and
  `HolFol.ceCdga_d_ofCochain` describe its grading and its differential.
* `HolFol.CEAlg.hom_ext`: two linear maps on the Chevalley–Eilenberg algebra are equal if they agree
  on the cochains of fixed degree. `HolFol.CEAlg.ext`: an element is determined by its components.
* `HolFol.ceHom` constructs a homomorphism between two Chevalley–Eilenberg algebras, possibly over
  different dg algebras, from linear maps between the cochains of degree `n`.

**Functions.** If `f₀` is a homomorphism from a commutative algebra `A₀` to the part of degree zero
of `𝓐`, then the elements of `A₀` are functions in the Chevalley–Eilenberg algebra, as constant
cochains (`HolFol.Cdga.Functions.toCE`). For a commutative algebra `A` in degree zero these are the
functions `HolFol.ceFunctions s`. The differential of a function `a` is `s.Q a`, which contains the
anchor (`HolFol.ceCdga_d_constCochain`).

* `HolFol.isConnected_ceFunctions`: if `𝓦` is zero in all degrees `i ≥ 0`, then the
  Chevalley–Eilenberg algebra has no elements of negative degree, and its elements of degree zero
  are the functions. The reason is that a word with `r` letters is zero or has degree at most `-r`.

**Pull-back.** An `L∞`-morphism `F` from `s` to `t` gives a homomorphism `HolFol.cePull F` from the
Chevalley–Eilenberg algebra of `t` to the Chevalley–Eilenberg algebra of `s`. It sends a cochain to
its composition with the map of coalgebras of `F`.

* `HolFol.cePull_id` and `HolFol.cePull_comp`: the pull-back is a contravariant functor.
* `HolFol.cePull_isOver`: the pull-back is the identity on functions.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

variable {k A W : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
  [AddCommGroup W] [Module k W] [Module A W]

/-! ### The cochains of fixed degree -/

/-- The cochains of degree `n` on `𝓦`: the linear maps from the words of `𝓦` to `A` which are
homogeneous of degree `n` and multilinear over `𝓐`. This is `homogLin` for maps with values in
`𝓐`. -/
def cochains (𝓦 : GrModule 𝓐 W) (n : ℤ) : Submodule k (GSym 𝓦.gr →ₗ[k] A) where
  carrier := {φ | IsHomog (GSym.gr 𝓦.gr) 𝓐.gr n φ ∧ IsLin 𝓦 n φ}
  add_mem' h h' := ⟨h.1.add h'.1, h.2.add h'.2⟩
  zero_mem' := ⟨isHomog_zero n, .zero⟩
  smul_mem' r _ h := ⟨h.1.smul r, h.2.smul r⟩

/-- The additive group of the cochains of degree `n`. The instance is stated separately, because
otherwise it is not found for families of such groups. -/
noncomputable instance cochains.instAddCommGroup (𝓦 : GrModule 𝓐 W) (n : ℤ) :
    AddCommGroup (cochains 𝓦 n) := Submodule.addCommGroup _

variable {𝓦 : GrModule 𝓐 W} {n m : ℤ}

theorem mem_cochains {φ : GSym 𝓦.gr →ₗ[k] A} :
    φ ∈ cochains 𝓦 n ↔ IsHomog (GSym.gr 𝓦.gr) 𝓐.gr n φ ∧ IsLin 𝓦 n φ := .rfl

theorem coe_units_smul_cochains (u : ℤˣ) (φ : cochains 𝓦 n) :
    ((u • φ : cochains 𝓦 n) : GSym 𝓦.gr →ₗ[k] A) = u • (φ : GSym 𝓦.gr →ₗ[k] A) :=
  map_units_smul (cochains 𝓦 n).subtype u φ

theorem constCochain_mem_cochains {a : A} (ha : a ∈ 𝓐.gr n) :
    constCochain 𝓦.gr a ∈ cochains 𝓦 n :=
  ⟨isHomog_constCochain ha, isLin_constCochain n a⟩

theorem cup_mem_cochains {φ ψ : GSym 𝓦.gr →ₗ[k] A} (hφ : φ ∈ cochains 𝓦 n)
    (hψ : ψ ∈ cochains 𝓦 m) : cup m φ ψ ∈ cochains 𝓦 (n + m) :=
  ⟨isHomog_cup hφ.1 hψ.1, isLin_cup hφ.1 hφ.2 hψ.2⟩

/-- The multiplication of the values of a cochain by an element of `𝓐` gives a cochain. -/
theorem smul_mem_cochains {a : A} (ha : a ∈ 𝓐.gr n) {φ : GSym 𝓦.gr →ₗ[k] A}
    (hφ : φ ∈ cochains 𝓦 m) : a • φ ∈ cochains 𝓦 (n + m) := by
  rw [← cup_constCochain_left m a φ]
  exact cup_mem_cochains (constCochain_mem_cochains ha) hφ

theorem smul_mem_cochains_of_mem_gr_zero {a : A} (ha : a ∈ 𝓐.gr 0) {φ : GSym 𝓦.gr →ₗ[k] A}
    (hφ : φ ∈ cochains 𝓦 n) : a • φ ∈ cochains 𝓦 n := by
  have h := smul_mem_cochains ha hφ
  rwa [zero_add] at h

theorem PreLInfAlgebroid.ceD_mem_cochains (s : PreLInfAlgebroid 𝓦) {φ : GSym 𝓦.gr →ₗ[k] A}
    (hφ : φ ∈ cochains 𝓦 n) : s.ceD n φ ∈ cochains 𝓦 (n + 1) :=
  ⟨s.isHomog_ceD hφ.1, s.isLin_ceD hφ.1 hφ.2⟩

theorem PreLInfAlgebroid.Q_mem_cochains (s : PreLInfAlgebroid 𝓦) {a : A} (ha : a ∈ 𝓐.gr n) :
    s.Q a ∈ cochains 𝓦 (n + 1) := ⟨s.isHomog_Q ha, s.isLin_Q ha⟩

/-- The product with a constant cochain of degree zero as the right factor. -/
theorem cup_constCochain_right {φ : GSym 𝓦.gr →ₗ[k] A} (hφ : φ ∈ cochains 𝓦 n) {a : A}
    (ha : a ∈ 𝓐.gr 0) : cup 0 φ (constCochain 𝓦.gr a) = a • φ := by
  rw [cup_comm hφ.1 (isHomog_constCochain ha), mul_zero, Int.negOnePow_zero, one_smul,
    cup_constCochain_left]

/-- The product of two constant cochains is the constant cochain of the product. -/
theorem cup_constCochain_constCochain (m : ℤ) (a b : A) :
    cup m (constCochain 𝓦.gr a) (constCochain 𝓦.gr b) = constCochain 𝓦.gr (a * b) :=
  (cup_constCochain_left m a _).trans (LinearMap.ext fun _ ↦ mul_smul_comm _ _ _)

variable (𝓦) in
/-- The constant cochains with values in the elements of degree `n` of `𝓐`. -/
noncomputable def constCochains (n : ℤ) : 𝓐.gr n →ₗ[k] cochains 𝓦 n where
  toFun a := ⟨constCochain 𝓦.gr (a : A), constCochain_mem_cochains a.2⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ smul_add _ _ _)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ smul_comm _ _ _)

/-! ### The algebra of cochains -/

/-- The product of two cochains of fixed degree. -/
noncomputable instance cochains.instGMul : GradedMonoid.GMul fun n ↦ cochains 𝓦 n where
  mul {_ m} φ ψ := ⟨cup m φ ψ, cup_mem_cochains φ.2 ψ.2⟩

/-- The unit is the constant cochain `1`. -/
noncomputable instance cochains.instGOne : GradedMonoid.GOne fun n ↦ cochains 𝓦 n where
  one := constCochains 𝓦 0 ⟨1, SetLike.GradedOne.one_mem⟩

/-- The cochains of fixed degree form a graded ring. -/
noncomputable instance cochains.instGRing : DirectSum.GRing fun n ↦ cochains 𝓦 n where
  mul_zero {_ m} φ := Subtype.ext (map_zero (cup m (φ : GSym 𝓦.gr →ₗ[k] A)))
  zero_mul {_ m} ψ := Subtype.ext (LinearMap.map_zero₂ (cup m) (ψ : GSym 𝓦.gr →ₗ[k] A))
  mul_add {_ m} φ _ _ := Subtype.ext (map_add (cup m (φ : GSym 𝓦.gr →ₗ[k] A)) _ _)
  add_mul {_ m} _ _ _ := Subtype.ext (LinearMap.map_add₂ (cup m) _ _ _)
  one_mul := fun ⟨m, φ, _⟩ ↦ Sigma.subtype_ext (zero_add m)
    ((cup_constCochain_left m 1 φ).trans (one_smul A φ))
  mul_one := fun ⟨n, φ, hφ⟩ ↦ Sigma.subtype_ext (add_zero n)
    ((cup_constCochain_right hφ SetLike.GradedOne.one_mem).trans (one_smul A φ))
  mul_assoc := fun ⟨n, φ, _⟩ ⟨m, ψ, _⟩ ⟨l, χ, _⟩ ↦ Sigma.subtype_ext (add_assoc n m l)
    (cup_assoc m l φ ψ χ)
  natCast n := constCochains 𝓦 0 ⟨n, SetLike.natCast_mem_graded 𝓐.gr n⟩
  natCast_zero := (congrArg _ (Subtype.ext Nat.cast_zero)).trans (map_zero _)
  natCast_succ n := (congrArg _ (Subtype.ext (Nat.cast_succ n))).trans (map_add _ _ _)
  intCast z := constCochains 𝓦 0 ⟨z, SetLike.intCast_mem_graded 𝓐.gr z⟩
  intCast_ofNat n := congrArg _ (Subtype.ext (Int.cast_natCast n))
  intCast_negSucc_ofNat n := (congrArg _ (Subtype.ext (Int.cast_negSucc n))).trans (map_neg _ _)

/-- The cochains of fixed degree form a graded algebra. The elements of `k` are constant
cochains. -/
noncomputable instance cochains.instGAlgebra : DirectSum.GAlgebra k fun n ↦ cochains 𝓦 n where
  toFun := (constCochains 𝓦 0 ∘ₗ (Algebra.linearMap k A).codRestrict (𝓐.gr 0)
    (SetLike.algebraMap_mem_graded 𝓐.gr)).toAddMonoidHom
  map_one := Subtype.ext (congrArg (constCochain 𝓦.gr) (map_one (algebraMap k A)))
  map_mul r r' := Sigma.subtype_ext (add_zero 0).symm <|
    (congrArg (constCochain 𝓦.gr) (map_mul (algebraMap k A) r r')).trans
      (cup_constCochain_constCochain 0 _ _).symm
  commutes r := fun ⟨n, φ, hφ⟩ ↦ Sigma.subtype_ext ((zero_add n).trans (add_zero n).symm)
    ((cup_constCochain_left n (algebraMap k A r) φ).trans
      (cup_constCochain_right hφ (SetLike.algebraMap_mem_graded 𝓐.gr r)).symm)
  smul_def r := fun ⟨n, φ, _⟩ ↦ Sigma.subtype_ext (zero_add n).symm
    ((algebraMap_smul A r φ).symm.trans (cup_constCochain_left n (algebraMap k A r) φ).symm)

variable (𝓦) in
/-- The Chevalley–Eilenberg algebra of cochains on `𝓦`: the direct sum of the modules of cochains of
degree `n` over all integers `n`. In each fixed degree `n` the cochains can have components with
infinitely many different numbers of letters. -/
def CEAlg : Type _ := ⨁ n : ℤ, cochains 𝓦 n

namespace CEAlg

/-- The ring structure of the Chevalley–Eilenberg algebra. The product of cochains of fixed degree
is `cup`; see `CEAlg.ofCochain_mul_ofCochain`. -/
noncomputable instance : Ring (CEAlg 𝓦) := inferInstanceAs (Ring (⨁ n : ℤ, cochains 𝓦 n))

/-- The structure of an algebra over `k` on the Chevalley–Eilenberg algebra. The elements of `k`
multiply the values of the cochains. -/
noncomputable instance : Algebra k (CEAlg 𝓦) :=
  inferInstanceAs (Algebra k (⨁ n : ℤ, cochains 𝓦 n))

/-- A cochain of degree `n` as an element of the Chevalley–Eilenberg algebra. -/
noncomputable def ofCochain (n : ℤ) : cochains 𝓦 n →ₗ[k] CEAlg 𝓦 :=
  DirectSum.lof k ℤ (fun n ↦ cochains 𝓦 n) n

/-- The component of degree `n` of an element of the Chevalley–Eilenberg algebra. -/
noncomputable def component (n : ℤ) : CEAlg 𝓦 →ₗ[k] cochains 𝓦 n :=
  DirectSum.component k ℤ (fun n ↦ cochains 𝓦 n) n

@[simp]
theorem component_ofCochain (φ : cochains 𝓦 n) : component n (ofCochain n φ) = φ :=
  DirectSum.component.lof_self k (M := fun n ↦ cochains 𝓦 n) n φ

theorem component_ofCochain_of_ne (h : m ≠ n) (φ : cochains 𝓦 m) :
    component n (ofCochain m φ) = 0 :=
  DirectSum.of_eq_of_ne (β := fun n ↦ cochains 𝓦 n) m n φ h.symm

/-- An element of the Chevalley–Eilenberg algebra is determined by its components. -/
@[ext]
theorem ext {x y : CEAlg 𝓦} (h : ∀ n, component n x = component n y) : x = y :=
  DirectSum.ext_component k h

theorem ofCochain_injective (n : ℤ) : Function.Injective (ofCochain (𝓦 := 𝓦) n) :=
  Function.LeftInverse.injective component_ofCochain

/-- To prove a property of all elements of the Chevalley–Eilenberg algebra, it is enough to prove it
for cochains of fixed degree and for sums. -/
@[elab_as_elim]
theorem induction_on {motive : CEAlg 𝓦 → Prop} (x : CEAlg 𝓦) (zero : motive 0)
    (ofCochain : ∀ n φ, motive (ofCochain n φ))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x :=
  DirectSum.induction_on x zero ofCochain add

section Lift

variable {X : Type*} [AddCommMonoid X] [Module k X]

/-- Two linear maps on the Chevalley–Eilenberg algebra are equal if they agree on the cochains of
fixed degree. -/
theorem hom_ext {f g : CEAlg 𝓦 →ₗ[k] X} (h : ∀ n φ, f (ofCochain n φ) = g (ofCochain n φ)) :
    f = g := DirectSum.linearMap_ext k fun n ↦ LinearMap.ext (h n)

/-- The linear map on the Chevalley–Eilenberg algebra which is `T n` on the cochains of
degree `n`. -/
noncomputable def lift (T : ∀ n, cochains 𝓦 n →ₗ[k] X) : CEAlg 𝓦 →ₗ[k] X :=
  DirectSum.toModule k ℤ X T

@[simp]
theorem lift_ofCochain (T : ∀ n, cochains 𝓦 n →ₗ[k] X) (φ : cochains 𝓦 n) :
    lift T (ofCochain n φ) = T n φ :=
  DirectSum.toModule_lof k (M := fun n ↦ cochains 𝓦 n) (φ := T) n φ

end Lift

/-- Equal cochains give equal elements, also if their degrees are given by different
expressions. -/
theorem ofCochain_congr (h : n = m) {φ : cochains 𝓦 n} {ψ : cochains 𝓦 m}
    (h' : (φ : GSym 𝓦.gr →ₗ[k] A) = ψ) : ofCochain n φ = ofCochain m ψ := by
  subst h
  exact congrArg _ (Subtype.ext h')

/-- The sum of two cochains, also if their degrees are given by different expressions. -/
theorem ofCochain_eq_add {l : ℤ} (hn : n = l) (hm : m = l) {χ : cochains 𝓦 l} {φ : cochains 𝓦 n}
    {ψ : cochains 𝓦 m} (h : (χ : GSym 𝓦.gr →ₗ[k] A) = φ + ψ) :
    ofCochain l χ = ofCochain n φ + ofCochain m ψ := by
  subst hn hm
  exact (congrArg _ (Subtype.ext h)).trans (map_add (ofCochain m) φ ψ)

theorem ofCochain_units_smul (u : ℤˣ) (φ : cochains 𝓦 n) :
    ofCochain n (u • φ) = u • ofCochain n φ := map_units_smul (ofCochain n) u φ

/-- The product of two cochains of fixed degree in the Chevalley–Eilenberg algebra is the product
`cup` of cochains. -/
theorem ofCochain_mul_ofCochain (φ : cochains 𝓦 n) (ψ : cochains 𝓦 m) :
    ofCochain n φ * ofCochain m ψ =
      ofCochain (n + m) ⟨cup m φ ψ, cup_mem_cochains φ.2 ψ.2⟩ :=
  DirectSum.of_mul_of (A := fun n ↦ cochains 𝓦 n) φ ψ

/-- The unit of the Chevalley–Eilenberg algebra is the constant cochain `1`. -/
theorem one_def : (1 : CEAlg 𝓦) =
    ofCochain 0 ⟨constCochain 𝓦.gr 1, constCochain_mem_cochains SetLike.GradedOne.one_mem⟩ := rfl

/-- The element `r` of `k` is the constant cochain with value `r`. -/
theorem algebraMap_apply (r : k) : algebraMap k (CEAlg 𝓦) r =
    ofCochain 0 ⟨constCochain 𝓦.gr (algebraMap k A r),
      constCochain_mem_cochains (SetLike.algebraMap_mem_graded 𝓐.gr r)⟩ := rfl

/-- The product with a constant cochain `a` as the left factor is the multiplication of the values
by `a`. -/
theorem constCochain_mul_ofCochain {a : A} (ha : a ∈ 𝓐.gr n) (φ : cochains 𝓦 m) :
    ofCochain n ⟨constCochain 𝓦.gr a, constCochain_mem_cochains ha⟩ * ofCochain m φ =
      ofCochain (n + m) ⟨a • (φ : GSym 𝓦.gr →ₗ[k] A), smul_mem_cochains ha φ.2⟩ :=
  (ofCochain_mul_ofCochain _ φ).trans (ofCochain_congr rfl (cup_constCochain_left m a _))

/-! ### The grading -/

variable (𝓦) in
/-- The part of degree `n` of the Chevalley–Eilenberg algebra consists of the cochains of
degree `n`. -/
noncomputable def gr (n : ℤ) : Submodule k (CEAlg 𝓦) := LinearMap.range (ofCochain (𝓦 := 𝓦) n)

theorem mem_gr {x : CEAlg 𝓦} : x ∈ gr 𝓦 n ↔ ∃ φ, ofCochain n φ = x := .rfl

theorem ofCochain_mem_gr (φ : cochains 𝓦 n) : ofCochain n φ ∈ gr 𝓦 n := ⟨φ, rfl⟩

/-- The Chevalley–Eilenberg algebra is graded by the degree of the cochains. -/
noncomputable instance : GradedAlgebra (gr 𝓦) where
  one_mem := ⟨_, rfl⟩
  mul_mem := by
    rintro n m _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
    exact ⟨_, (ofCochain_mul_ofCochain φ ψ).symm⟩
  toDecomposition := .ofLinearMap _
    (lift fun n ↦ lof k ℤ (fun n ↦ gr 𝓦 n) n ∘ₗ (ofCochain n).rangeRestrict)
    (hom_ext fun n φ ↦ by
      rw [LinearMap.comp_apply, lift_ofCochain]
      exact coeLinearMap_lof (gr 𝓦) n _)
    (DirectSum.linearMap_ext k fun n ↦ LinearMap.ext fun ⟨_, φ, hφ⟩ ↦ by
      subst hφ
      rw [LinearMap.comp_apply, LinearMap.comp_apply, coeLinearMap_lof]
      exact lift_ofCochain _ φ)

/-- The part of degree `n` of an element is given by the component of degree `n`. -/
theorem coe_decompose (x : CEAlg 𝓦) (n : ℤ) :
    (decompose (gr 𝓦) x n : CEAlg 𝓦) = ofCochain n (component n x) := by
  induction x using CEAlg.induction_on with
  | zero => rw [decompose_zero, map_zero, map_zero]; rfl
  | ofCochain m φ =>
    obtain rfl | h := eq_or_ne m n
    · rw [decompose_of_mem_same _ (ofCochain_mem_gr φ), component_ofCochain]
    · rw [decompose_of_mem_ne _ (ofCochain_mem_gr φ) h, component_ofCochain_of_ne h, map_zero]
  | add x y hx hy =>
    rw [decompose_add, DirectSum.add_apply, Submodule.coe_add, hx, hy, map_add, map_add]

/-- A submodule contains an element if it contains the components of this element. -/
theorem mem_of_component_mem {S : Submodule k (CEAlg 𝓦)} {x : CEAlg 𝓦}
    (h : ∀ n, ofCochain n (component n x) ∈ S) : x ∈ S := by
  classical
  rw [← sum_support_decompose (gr 𝓦) x]
  exact sum_mem fun n _ ↦ by rw [coe_decompose]; exact h n

/-! ### The differential -/

/-- The differential of the Chevalley–Eilenberg algebra. On the cochains of degree `n` it is
`PreLInfAlgebroid.ceD n`. -/
noncomputable def d (s : PreLInfAlgebroid 𝓦) : CEAlg 𝓦 →ₗ[k] CEAlg 𝓦 :=
  lift fun n ↦ ofCochain (n + 1) ∘ₗ (s.ceD n).restrict fun _ ↦ s.ceD_mem_cochains

theorem d_ofCochain (s : PreLInfAlgebroid 𝓦) (φ : cochains 𝓦 n) :
    d s (ofCochain n φ) = ofCochain (n + 1) ⟨s.ceD n φ, s.ceD_mem_cochains φ.2⟩ :=
  lift_ofCochain _ φ

end CEAlg

open CEAlg

/-- **The Chevalley–Eilenberg algebra of an `L∞`-algebroid as a commutative dg algebra.** Its
elements of degree `n` are the cochains of degree `n`. The graded algebra depends only on `𝓦`, and
the differential is given by the brackets, the anchors and the differential of `𝓐`. -/
noncomputable def ceCdga (s : LInfAlgebroid 𝓦) : Cdga k (CEAlg 𝓦) where
  gr := CEAlg.gr 𝓦
  d := CEAlg.d s.toPreLInfAlgebroid
  comm := by
    rintro n m _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
    rw [ofCochain_mul_ofCochain, ofCochain_mul_ofCochain, ← ofCochain_units_smul]
    refine ofCochain_congr (add_comm n m) ?_
    rw [coe_units_smul_cochains]
    exact cup_comm φ.2.1 ψ.2.1
  d_mem := by
    rintro n _ ⟨φ, rfl⟩
    exact ⟨_, (d_ofCochain _ φ).symm⟩
  d_mul := by
    rintro n _ ⟨φ, rfl⟩ y
    induction y using CEAlg.induction_on with
    | zero => simp
    | add x y hx hy => rw [mul_add, map_add, hx, hy, mul_add, map_add, mul_add, smul_add]; abel
    | ofCochain m ψ =>
      rw [ofCochain_mul_ofCochain, d_ofCochain, d_ofCochain, d_ofCochain, ofCochain_mul_ofCochain,
        ofCochain_mul_ofCochain, ← ofCochain_units_smul]
      refine ofCochain_eq_add (add_right_comm n 1 m) (add_assoc n m 1).symm ?_
      rw [coe_units_smul_cochains]
      exact s.ceD_cup φ.2.1 ψ.2.1
  d_d := LinearMap.congr_fun (f := CEAlg.d _ ∘ₗ CEAlg.d _) (g := 0) <| hom_ext fun n φ ↦ by
    rw [LinearMap.comp_apply, d_ofCochain, d_ofCochain]
    exact (congrArg _ (Subtype.ext (s.ceD_ceD φ.2.1))).trans (map_zero _)

section Cdga

variable (s : LInfAlgebroid 𝓦)

/-- The elements of degree `n` of the Chevalley–Eilenberg algebra are the cochains of degree
`n`. -/
theorem mem_ceCdga_gr {x : CEAlg 𝓦} : x ∈ (ceCdga s).gr n ↔ ∃ φ, ofCochain n φ = x := .rfl

theorem ofCochain_mem_ceCdga_gr (φ : cochains 𝓦 n) : ofCochain n φ ∈ (ceCdga s).gr n := ⟨φ, rfl⟩

/-- The part of degree `n` of an element is given by the component of degree `n`. -/
theorem coe_decompose_ceCdga (x : CEAlg 𝓦) (n : ℤ) :
    (decompose (ceCdga s).gr x n : CEAlg 𝓦) = ofCochain n (component n x) := coe_decompose x n

/-- The differential of a cochain of degree `n` is given by `PreLInfAlgebroid.ceD n`. -/
theorem ceCdga_d_ofCochain (φ : cochains 𝓦 n) : (ceCdga s).d (ofCochain n φ) =
    ofCochain (n + 1) ⟨s.ceD n φ, s.ceD_mem_cochains φ.2⟩ := d_ofCochain _ φ

/-- The differential of a constant cochain `a` is `Q a`. Its value on the empty word is the
differential of `a`, and its value on one letter is the anchor. -/
theorem ceCdga_d_constCochain {a : A} (ha : a ∈ 𝓐.gr n) :
    (ceCdga s).d (ofCochain n ⟨constCochain 𝓦.gr a, constCochain_mem_cochains ha⟩) =
      ofCochain (n + 1) ⟨s.Q a, s.Q_mem_cochains ha⟩ :=
  (ceCdga_d_ofCochain s _).trans (ofCochain_congr rfl (s.ceD_const n a))

end Cdga

/-! ### Homomorphisms of Chevalley–Eilenberg algebras -/

section Hom

/-- Two homomorphisms on the Chevalley–Eilenberg algebra are equal if they agree on the cochains of
fixed degree. -/
theorem ceCdga_hom_ext {s : LInfAlgebroid 𝓦} {B : Type*} [Ring B] [Algebra k B] {𝓑 : Cdga k B}
    {f g : CdgaHom (ceCdga s) 𝓑}
    (h : ∀ n φ, f.toAlgHom (ofCochain n φ) = g.toAlgHom (ofCochain n φ)) : f = g :=
  CdgaHom.ext <| LinearMap.congr_fun (f := f.toAlgHom.toLinearMap) (g := g.toAlgHom.toLinearMap)
    (hom_ext h)

variable {A' W' : Type*} [Ring A'] [Algebra k A'] {𝓐' : Cdga k A'}
  [AddCommGroup W'] [Module k W'] [Module A' W'] {𝓦' : GrModule 𝓐' W'}

/-- The linear map between two Chevalley–Eilenberg algebras, possibly over different dg algebras,
which is `T n` on the cochains of degree `n`. -/
noncomputable def CEAlg.gradedMap (T : ∀ n, cochains 𝓦 n →ₗ[k] cochains 𝓦' n) :
    CEAlg 𝓦 →ₗ[k] CEAlg 𝓦' := lift fun n ↦ ofCochain n ∘ₗ T n

@[simp]
theorem CEAlg.gradedMap_ofCochain (T : ∀ n, cochains 𝓦 n →ₗ[k] cochains 𝓦' n)
    (φ : cochains 𝓦 n) : gradedMap T (ofCochain n φ) = ofCochain n (T n φ) := lift_ofCochain _ φ

/-- The homomorphism between the Chevalley–Eilenberg algebras of two `L∞`-algebroids, possibly over
different dg algebras, which is `T n` on the cochains of degree `n`. The maps `T n` have to respect
the constant cochain `1`, the products and the differentials. -/
noncomputable def ceHom (s : LInfAlgebroid 𝓦) (t : LInfAlgebroid 𝓦')
    (T : ∀ n, cochains 𝓦 n →ₗ[k] cochains 𝓦' n)
    (map_one : (T 0 ⟨constCochain 𝓦.gr 1, constCochain_mem_cochains SetLike.GradedOne.one_mem⟩ :
      GSym 𝓦'.gr →ₗ[k] A') = constCochain 𝓦'.gr 1)
    (map_cup : ∀ {n m} (φ : cochains 𝓦 n) (ψ : cochains 𝓦 m),
      (T (n + m) ⟨cup m φ ψ, cup_mem_cochains φ.2 ψ.2⟩ : GSym 𝓦'.gr →ₗ[k] A') =
        cup m (T n φ : GSym 𝓦'.gr →ₗ[k] A') (T m ψ))
    (map_ceD : ∀ {n} (φ : cochains 𝓦 n),
      (T (n + 1) ⟨s.ceD n φ, s.ceD_mem_cochains φ.2⟩ : GSym 𝓦'.gr →ₗ[k] A') = t.ceD n (T n φ)) :
    CdgaHom (ceCdga s) (ceCdga t) where
  toAlgHom := .ofLinearMap (gradedMap T)
    ((gradedMap_ofCochain T _).trans (congrArg (ofCochain 0) (Subtype.ext map_one))) <|
    (LinearMap.map_mul_iff _).2 <| hom_ext fun n φ ↦ hom_ext fun m ψ ↦ by
      change gradedMap T (ofCochain n φ * ofCochain m ψ) =
        gradedMap T (ofCochain n φ) * gradedMap T (ofCochain m ψ)
      rw [ofCochain_mul_ofCochain, gradedMap_ofCochain, gradedMap_ofCochain, gradedMap_ofCochain,
        ofCochain_mul_ofCochain]
      exact congrArg _ (Subtype.ext (map_cup φ ψ))
  map_mem := by
    rintro n _ ⟨φ, rfl⟩
    exact ⟨T n φ, (gradedMap_ofCochain T φ).symm⟩
  map_d := LinearMap.congr_fun (f := gradedMap T ∘ₗ (ceCdga s).d)
    (g := (ceCdga t).d ∘ₗ gradedMap T) <| hom_ext fun n φ ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ceCdga_d_ofCochain, gradedMap_ofCochain,
        gradedMap_ofCochain, ceCdga_d_ofCochain]
      exact congrArg _ (Subtype.ext (map_ceD φ))

/-- The value of `ceHom` on a cochain of degree `n` is given by `T n`. -/
theorem ceHom_ofCochain {s : LInfAlgebroid 𝓦} {t : LInfAlgebroid 𝓦'}
    {T : ∀ n, cochains 𝓦 n →ₗ[k] cochains 𝓦' n} (h₁ h₂ h₃) (φ : cochains 𝓦 n) :
    (ceHom s t T h₁ h₂ h₃).toAlgHom (ofCochain n φ) = ofCochain n (T n φ) :=
  gradedMap_ofCochain T φ

end Hom

/-! ### Functions -/

section Functions

/-- The functions of a commutative algebra `A`, as a dg algebra in degree zero, are its elements. -/
noncomputable def Cdga.Functions.ofComm (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] :
    (Cdga.ofComm k A).Functions A where
  toAlgHom := .id k A
  map_mem := Cdga.mem_ofComm_gr_zero

/-- A commutative algebra in degree zero has no elements of negative degree, and its elements of
degree zero are the functions. -/
theorem Cdga.Functions.isConnected_ofComm (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] :
    (Cdga.Functions.ofComm k A).IsConnected where
  injective := Function.injective_id
  isNonneg := (Cdga.isFormAlgebra_ofComm k A).isNonneg
  exists_eq b _ := ⟨b, rfl⟩

variable {A₀ : Type*} [CommRing A₀] [Algebra k A₀] (f₀ : 𝓐.Functions A₀) (s : LInfAlgebroid 𝓦)

/-- The functions in `𝓐` as functions in the Chevalley–Eilenberg algebra: the function `a` is the
constant cochain with value `a`. -/
noncomputable def Cdga.Functions.toCE : (ceCdga s).Functions A₀ where
  toAlgHom := .ofLinearMap
    (ofCochain 0 ∘ₗ constCochains 𝓦 0 ∘ₗ f₀.toAlgHom.toLinearMap.codRestrict (𝓐.gr 0) f₀.map_mem)
    (congrArg (ofCochain 0) (Subtype.ext (congrArg (constCochain 𝓦.gr) (map_one f₀.toAlgHom))))
    fun a b ↦ .trans (ofCochain_congr (add_zero 0).symm
      ((congrArg (constCochain 𝓦.gr) (map_mul f₀.toAlgHom a b)).trans
        (cup_constCochain_constCochain 0 _ _).symm)) (ofCochain_mul_ofCochain _ _).symm
  map_mem _ := ⟨_, rfl⟩

/-- The function `a` in the Chevalley–Eilenberg algebra is the constant cochain with value `a`. -/
theorem Cdga.Functions.toCE_apply (a : A₀) : (f₀.toCE s).toAlgHom a =
    ofCochain 0 ⟨constCochain 𝓦.gr (f₀.toAlgHom a), constCochain_mem_cochains (f₀.map_mem a)⟩ := rfl

/-- The product of a function `a` and a cochain is the multiplication of the values of the cochain
by `a`. -/
theorem Cdga.Functions.toCE_mul_ofCochain (a : A₀) (φ : cochains 𝓦 n) :
    (f₀.toCE s).toAlgHom a * ofCochain n φ =
      ofCochain n ⟨f₀.toAlgHom a • (φ : GSym 𝓦.gr →ₗ[k] A),
        smul_mem_cochains_of_mem_gr_zero (f₀.map_mem a) φ.2⟩ :=
  (constCochain_mul_ofCochain (f₀.map_mem a) φ).trans (ofCochain_congr (zero_add n) rfl)

/-- If `𝓐` has no elements of negative degree and `𝓦` is zero in all degrees `i ≥ 0`, then the
cochains of degree `n ≤ 0` are constant. A word with `r` letters is zero or has degree at most `-r`.
So its value has negative degree if `r > 0`. -/
theorem eq_constCochain_of_nonpos (hA : 𝓐.IsNonneg) (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥) (hn : n ≤ 0)
    {φ : GSym 𝓦.gr →ₗ[k] A} (hφ : φ ∈ cochains 𝓦 n) : φ = constCochain 𝓦.gr (φ 1) := by
  refine LinearMap.ext <| mem_of_word (S := LinearMap.eqLocus φ (constCochain 𝓦.gr (φ 1)))
    fun l c hc ↦ ?_
  rw [LinearMap.mem_eqLocus, constCochain_apply]
  cases hc with
  | one => rw [counit_one, one_smul]
  | @cons i x hx l c hc =>
    rw [counit_ι_mul, zero_smul]
    rcases eq_zero_or_sum_le_of_word neg (hc.cons hx) with h | h
    · rw [h, map_zero]
    · have h' := hφ.1 _ _ ((hc.cons hx).mem_wt fun i ↦ i)
      rw [List.length_cons] at h
      rwa [List.map_id', hA _ (by lia)] at h'

variable {f₀} in
/-- Suppose that `𝓐` has no elements of negative degree, that its elements of degree zero are the
functions, and that `𝓦` is zero in all degrees `i ≥ 0`. Then the Chevalley–Eilenberg algebra has no
elements of negative degree, and its elements of degree zero are the functions. -/
theorem Cdga.Functions.IsConnected.toCE (h : f₀.IsConnected) (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥) :
    (f₀.toCE s).IsConnected where
  injective a b hab := h.injective <| by
    have h' := LinearMap.congr_fun (congrArg Subtype.val (ofCochain_injective 0 hab)) 1
    change counit 𝓦.gr 1 • f₀.toAlgHom a = counit 𝓦.gr 1 • f₀.toAlgHom b at h'
    rwa [counit_one, one_smul, one_smul] at h'
  isNonneg n hn := (Submodule.eq_bot_iff _).2 <| by
    rintro _ ⟨φ, rfl⟩
    have h₁ := φ.2.1 0 1 SetLike.GradedOne.one_mem
    have h₂ := eq_constCochain_of_nonpos h.isNonneg neg hn.le φ.2
    rw [zero_add, h.isNonneg n hn, Submodule.mem_bot] at h₁
    rw [h₁] at h₂
    exact (congrArg (ofCochain n) (Subtype.ext (h₂.trans
      (LinearMap.ext fun _ ↦ smul_zero _)))).trans (map_zero _)
  exists_eq := by
    rintro _ ⟨φ, rfl⟩
    obtain ⟨a, ha⟩ := h.exists_eq _ (φ.2.1 0 1 SetLike.GradedOne.one_mem)
    exact ⟨a, congrArg (ofCochain 0) (Subtype.ext ((congrArg (constCochain 𝓦.gr) ha).trans
      (eq_constCochain_of_nonpos h.isNonneg neg le_rfl φ.2).symm))⟩

end Functions

section Comm

variable {k A W : Type*} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup W] [Module k W]
  [Module A W] {𝓦 : GrModule (Cdga.ofComm k A) W} (s : LInfAlgebroid 𝓦)

/-- The functions in the Chevalley–Eilenberg algebra of an `L∞`-algebroid over a commutative algebra
`A` in degree zero: the constant cochains with values in `A`. -/
noncomputable def ceFunctions : (ceCdga s).Functions A := (Cdga.Functions.ofComm k A).toCE s

/-- The function `a` in the Chevalley–Eilenberg algebra is the constant cochain with value `a`. -/
theorem ceFunctions_apply (a : A) : (ceFunctions s).toAlgHom a =
    ofCochain 0 ⟨constCochain 𝓦.gr a, constCochain_mem_cochains (Cdga.mem_ofComm_gr_zero a)⟩ := rfl

/-- The product of a function `a` and a cochain is the multiplication of the values of the cochain
by `a`. -/
theorem ceFunctions_mul_ofCochain (a : A) (φ : cochains 𝓦 n) :
    (ceFunctions s).toAlgHom a * ofCochain n φ =
      ofCochain n ⟨a • (φ : GSym 𝓦.gr →ₗ[k] A),
        smul_mem_cochains_of_mem_gr_zero (Cdga.mem_ofComm_gr_zero a) φ.2⟩ :=
  (Cdga.Functions.ofComm k A).toCE_mul_ofCochain s a φ

/-- **The Chevalley–Eilenberg algebra of an `L∞`-algebroid in negative degrees is connected.** Let
`𝓦` be zero in all degrees `i ≥ 0`. Then there are no cochains of negative degree, and the cochains
of degree zero are the functions. -/
theorem isConnected_ceFunctions (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥) : (ceFunctions s).IsConnected :=
  (Cdga.Functions.isConnected_ofComm k A).toCE s neg

end Comm

/-! ### The pull-back along an `L∞`-morphism -/

section PullBack

variable [Algebra ℚ k] {M P : Type*} [AddCommGroup M] [Module k M] [Module A M]
  [AddCommGroup P] [Module k P] [Module A P] {𝓜 : GrModule 𝓐 M} {𝓟 : GrModule 𝓐 P}

/-- Let `F` be a multilinear map of degree zero from the words of `𝓦` to `𝓜` which vanishes on the
empty word. The composition with the map of coalgebras which is given by the Taylor coefficients `F`
preserves the cochains of degree `n`. -/
theorem comp_expo_mem_cochains {F : GSym 𝓦.gr →ₗ[k] M} (hF : IsHomog (GSym.gr 𝓦.gr) 𝓜.gr 0 F)
    (hF1 : F 1 = 0) (hF' : IsLin 𝓦 0 F) {φ : GSym 𝓜.gr →ₗ[k] A} (hφ : φ ∈ cochains 𝓜 n) :
    φ ∘ₗ expo (ℳ := 𝓜.gr) F ∈ cochains 𝓦 n := by
  have h := hφ.1.comp (isHomog_expo hF hF1)
  rw [zero_add] at h
  exact ⟨h, hφ.2.comp_expo hF hF1 hF'⟩

theorem LInfHom.comp_expo_mem_cochains {s : PreLInfAlgebroid 𝓦} {t : PreLInfAlgebroid 𝓜}
    (F : LInfHom s t) {φ : GSym 𝓜.gr →ₗ[k] A} (hφ : φ ∈ cochains 𝓜 n) :
    φ ∘ₗ expo F.F ∈ cochains 𝓦 n :=
  HolFol.comp_expo_mem_cochains F.isHomog_F F.F_one F.isLin_F hφ

variable {s : LInfAlgebroid 𝓦} {t : LInfAlgebroid 𝓜} {r : LInfAlgebroid 𝓟}

/-- **The pull-back of cochains along an `L∞`-morphism `F`, as a homomorphism of dg algebras.** It
sends a cochain `φ` to its composition with the map of coalgebras of `F`. -/
noncomputable def cePull (F : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid) :
    CdgaHom (ceCdga t) (ceCdga s) :=
  ceHom t s (fun _ ↦ (LinearMap.lcomp k A (expo F.F)).restrict fun _ ↦ F.comp_expo_mem_cochains)
    (F.constCochain_comp_expo 1) (fun {_ m} φ ψ ↦ (F.cup_comp_expo m φ ψ).symm)
    fun {n} φ ↦ (F.ceD_comp_expo n φ).symm

/-- The pull-back of a cochain `φ` is `φ ∘ₗ expo F.F`. -/
theorem cePull_ofCochain (F : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid)
    (φ : cochains 𝓜 n) : (cePull F).toAlgHom (ofCochain n φ) =
      ofCochain n ⟨φ ∘ₗ expo F.F, F.comp_expo_mem_cochains φ.2⟩ := ceHom_ofCochain _ _ _ φ

/-- The pull-back along the identity is the identity. -/
theorem cePull_id [IsScalarTower k A W] (s : LInfAlgebroid 𝓦) :
    cePull (LInfHom.id s.toPreLInfAlgebroid) = CdgaHom.id (ceCdga s) :=
  ceCdga_hom_ext fun n φ ↦ (cePull_ofCochain _ φ).trans <| congrArg (ofCochain n) <| Subtype.ext <|
    LinearMap.ext fun c ↦ congrArg (φ : GSym 𝓦.gr →ₗ[k] A) (LInfHom.expo_id c)

/-- The pull-back along a composition is the composition of the pull-backs. -/
theorem cePull_comp [IsScalarTower k A P] (G : LInfHom t.toPreLInfAlgebroid r.toPreLInfAlgebroid)
    (F : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid) :
    cePull (G.comp F) = (cePull F).comp (cePull G) :=
  ceCdga_hom_ext fun n φ ↦ by
    change _ = (cePull F).toAlgHom ((cePull G).toAlgHom (ofCochain n φ))
    rw [cePull_ofCochain, cePull_ofCochain, cePull_ofCochain]
    exact congrArg (ofCochain n) <| Subtype.ext <|
      LinearMap.ext fun c ↦ congrArg (φ : GSym 𝓟.gr →ₗ[k] A) (LInfHom.expo_comp G F c)

/-- The pull-back is the identity on the functions which come from functions in `𝓐`. -/
theorem cePull_isOver_toCE {A₀ : Type*} [CommRing A₀] [Algebra k A₀] (f₀ : 𝓐.Functions A₀)
    (F : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid) :
    (cePull F).IsOver (f₀.toCE t) (f₀.toCE s) := fun a ↦
  (cePull_ofCochain F _).trans <| congrArg (ofCochain 0) <| Subtype.ext <|
    F.constCochain_comp_expo (f₀.toAlgHom a)

end PullBack

/-- The pull-back along an `L∞`-morphism over a commutative algebra `A` in degree zero is the
identity on functions. -/
theorem cePull_isOver {k A W M : Type*} [CommRing k] [Algebra ℚ k] [CommRing A] [Algebra k A]
    [AddCommGroup W] [Module k W] [Module A W] [AddCommGroup M] [Module k M] [Module A M]
    {𝓦 : GrModule (Cdga.ofComm k A) W} {𝓜 : GrModule (Cdga.ofComm k A) M} {s : LInfAlgebroid 𝓦}
    {t : LInfAlgebroid 𝓜} (F : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid) :
    (cePull F).IsOver (ceFunctions t) (ceFunctions s) := cePull_isOver_toCE _ F

end HolFol
