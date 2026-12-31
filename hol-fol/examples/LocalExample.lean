import HolFol.LocalComparison
import HolFol.Example
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Tactic.LinearCombination

/-!
# An example for the comparison with a holomorphic model

This file shows that all hypotheses of `HolFol.isContractibleKan_local_comparisons` can hold at the
same time in an example which is not trivial. The forms have a nonzero part of degree one and a
nonzero differential, the foliation is singular, and the restriction to the open set is not an
isomorphism. It is a polynomial model in one antiholomorphic variable and not the Dolbeault complex
itself. The model is the one of `examples/DolbeaultExample.lean`.

## The data

* `O = ℚ[x, y]`, and `F` is the ideal `(x, y)` of `O`, where `f` stands for the vector field `f ∂ₓ`.
* The holomorphic model is the Koszul complex over `O` with the explicit structure
  `HolFol.xyModel b`, where `b ∈ O` is any parameter.
* `A₀ = O[z̄]` and `𝓐 = A₀ ⊕ A₀ ε` with `|ε| = 1`, `ε² = 0` and `d a = (∂a/∂z̄) ε`, so that `ε`
  plays the role of `dz̄`.
* `𝓛 = 𝓐 ⊗ F` is the Dolbeault dg Lie algebroid over `𝓐`. The field `f ∂ₓ` acts on the coefficients
  of the forms.
* `𝓔` is the Koszul complex with coefficients in `𝓐`. Its differential is `d₀ + ε ∇`, where `d₀` is
  the Koszul differential and `∇` is a connection along `∂/∂z̄` which depends on a parameter `c`,
  any element of `A₀`. The `L∞`-algebroid on `𝓔[1]` is given by the transfer theorem.
* The open set is `U = {f ≠ 0}` for any `f ∈ A₀`. The functions on `U` are `A₀' = A₀[1/f]`, the
  forms are `𝓐' = A₀' ⊕ A₀' ε`, and `φ : 𝓐 → 𝓐'` is the localization. The module `𝓔'` is the Koszul
  complex with coefficients in `𝓐'`, for the restriction of `c`.

The algebra `O` does not depend on `f`. For `f = z̄` it consists of all functions on `U` which are
killed by `∂/∂z̄`; this is `exists_of_dbar_eq_zero`. For other `f`, for example `f = x - 1`, there
are more such functions. The theorem does not need that `O` contains all of them.

## The content of the sections

* `Algebra` and `Modules`: the algebra `R[ε]`, and the forms with values in a complex over `R` with
  a connection. They are taken from the file `DolbeaultExample.lean` named above.
* `Derivations`: the extension of a derivation to a localization.
* `Charts` and `Resolution`: the construction of `𝓐`, `𝓛` and of the resolution `𝓔 → 𝓛` for any flat
  algebra `R` over `O` with commuting derivations `∂/∂z̄` and `∂/∂x`, where `∂/∂z̄` is zero on `O`.
* `Restriction` and `SourceRestriction`: for a homomorphism `R → R'` of such algebras the
  constructions over `R'` are the base changes of those over `R`.
* `Example`: the algebras `A₀` and `A₀[1/f]`.
* `Theorem`: `example_nontrivial` lists the properties which show that the example is not trivial,
  and `exists_local_comparison` applies the theorem.
-/

namespace LocalExample

open HolFol HolFol.GSym DirectSum TensorProduct DualNumber TrivSqZeroExt

section Algebra

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

variable (k R) in
/-- The grading of `R[ε]` by form degree: `R` has degree zero and `R ε` has degree one. -/
noncomputable def dolbeaultGr : ℤ → Submodule k R[ε] := prodGr (concGr k R 0) (concGr k R 1)

noncomputable instance : Decomposition (dolbeaultGr k R) :=
  inferInstanceAs (Decomposition (prodGr (concGr k R 0) (concGr k R 1)))

theorem mem_dolbeaultGr {i : ℤ} {a : R[ε]} :
    a ∈ dolbeaultGr k R i ↔ (i = 0 ∨ a.fst = 0) ∧ (i = 1 ∨ a.snd = 0) :=
  and_congr mem_concGr mem_concGr

/-- A homogeneous element of `R[ε]` is of the form `r` or `r ε`. -/
theorem dolbeaultGr_cases {i : ℤ} {a : R[ε]} (ha : a ∈ dolbeaultGr k R i) :
    (i = 0 ∧ ∃ r, a = inl r) ∨ (i = 1 ∧ ∃ r, a = inr r) ∨ a = 0 := by
  obtain ⟨rfl | h₀, h₁⟩ := mem_dolbeaultGr.1 ha
  · exact .inl ⟨rfl, a.fst, TrivSqZeroExt.ext rfl (by simpa using h₁)⟩
  · rcases h₁ with rfl | h₁
    · exact .inr (.inl ⟨rfl, a.snd, TrivSqZeroExt.ext h₀ rfl⟩)
    · exact .inr (.inr (TrivSqZeroExt.ext h₀ h₁))

noncomputable instance : GradedAlgebra (dolbeaultGr k R) where
  one_mem := by simp [mem_dolbeaultGr]
  mul_mem i j a b ha hb := by
    rcases dolbeaultGr_cases ha with ⟨rfl, r, rfl⟩ | ⟨rfl, r, rfl⟩ | rfl <;>
    rcases dolbeaultGr_cases hb with ⟨rfl, s, rfl⟩ | ⟨rfl, s, rfl⟩ | rfl <;>
    simp [mem_dolbeaultGr]

/-- The dg algebra `R[ε]` with `|ε| = 1` and the differential `d a = (δ a) ε`. -/
noncomputable def dolbeaultCdga (δ : Derivation k R R) : Cdga k R[ε] where
  gr := dolbeaultGr k R
  d :=
    { toFun a := inr (δ a.fst)
      map_add' a b := by ext <;> simp
      map_smul' r a := by ext <;> simp }
  comm {i j a b} ha hb := by
    rcases dolbeaultGr_cases ha with ⟨rfl, r, rfl⟩ | ⟨rfl, r, rfl⟩ | rfl <;>
    rcases dolbeaultGr_cases hb with ⟨rfl, s, rfl⟩ | ⟨rfl, s, rfl⟩ | rfl <;>
    ext <;> simp [mul_comm]
  d_mem {i a} ha := by
    rcases dolbeaultGr_cases ha with ⟨rfl, r, rfl⟩ | ⟨rfl, r, rfl⟩ | rfl <;> simp [mem_dolbeaultGr]
  d_mul {i a} ha b := by
    rcases dolbeaultGr_cases ha with ⟨rfl, r, rfl⟩ | ⟨rfl, r, rfl⟩ | rfl <;>
      ext <;> simp [mul_comm, add_comm]
  d_d a := by simp

theorem dolbeaultCdga_d (δ : Derivation k R R) (a : R[ε]) :
    (dolbeaultCdga δ).d a = inr (δ a.fst) := rfl

/-- The dg algebra `R[ε]` satisfies the hypotheses on the algebra of forms. It is flat over `R`,
because it is free of rank two. -/
theorem isFormAlgebra_dolbeaultCdga (δ : Derivation k R R) :
    (dolbeaultCdga δ).IsFormAlgebra R where
  isNonneg i hi := (Submodule.eq_bot_iff _).2 fun a ha ↦
    have h := mem_dolbeaultGr.1 ha
    TrivSqZeroExt.ext (h.1.resolve_left (by lia)) (h.2.resolve_left (by lia))
  bounded := ⟨2, fun i hi ↦ (Submodule.eq_bot_iff _).2 fun a ha ↦
    have h := mem_dolbeaultGr.1 ha
    TrivSqZeroExt.ext (h.1.resolve_left (by lia)) (h.2.resolve_left (by lia))⟩
  flat := inferInstanceAs (Module.Flat R (R × R))
  algebraMap_mem _ := mem_dolbeaultGr.2 ⟨.inl rfl, .inr rfl⟩

end Algebra

section Modules

variable {k R N : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- The module `R[ε] ⊗ N` of forms with values in `N`. The pair `(m, n)` stands for `m + ε n`. -/
def FormsIn (N : Type*) : Type _ := N × N

namespace FormsIn

/-- The element `m + ε n`. -/
def mk (m n : N) : FormsIn N := (m, n)

@[simp] theorem fst_mk (m n : N) : (mk m n).1 = m := rfl

@[simp] theorem snd_mk (m n : N) : (mk m n).2 = n := rfl

@[ext]
theorem ext {u v : FormsIn N} (h₁ : u.1 = v.1) (h₂ : u.2 = v.2) : u = v := Prod.ext h₁ h₂

variable [AddCommGroup N] [Module k N] [Module R N]

noncomputable instance : AddCommGroup (FormsIn N) := inferInstanceAs (AddCommGroup (N × N))

noncomputable instance : Module k (FormsIn N) := inferInstanceAs (Module k (N × N))

@[simp] theorem mk_zero : mk (0 : N) 0 = 0 := rfl
@[simp] theorem fst_zero : (0 : FormsIn N).1 = 0 := rfl
@[simp] theorem snd_zero : (0 : FormsIn N).2 = 0 := rfl
@[simp] theorem fst_add (u v : FormsIn N) : (u + v).1 = u.1 + v.1 := rfl
@[simp] theorem snd_add (u v : FormsIn N) : (u + v).2 = u.2 + v.2 := rfl
@[simp] theorem fst_neg (u : FormsIn N) : (-u).1 = -u.1 := rfl
@[simp] theorem snd_neg (u : FormsIn N) : (-u).2 = -u.2 := rfl
@[simp] theorem fst_sub (u v : FormsIn N) : (u - v).1 = u.1 - v.1 := rfl
@[simp] theorem snd_sub (u v : FormsIn N) : (u - v).2 = u.2 - v.2 := rfl
@[simp] theorem fst_smul (r : k) (u : FormsIn N) : (r • u).1 = r • u.1 := rfl
@[simp] theorem snd_smul (r : k) (u : FormsIn N) : (r • u).2 = r • u.2 := rfl

/-- The action `(r + s ε) (m + ε n) = r m + ε (r n + s m)`. -/
instance : SMul R[ε] (FormsIn N) := ⟨fun a u ↦ (a.fst • u.1, a.fst • u.2 + a.snd • u.1)⟩

@[simp] theorem fst_forms_smul (a : R[ε]) (u : FormsIn N) : (a • u).1 = a.fst • u.1 := rfl
@[simp] theorem snd_forms_smul (a : R[ε]) (u : FormsIn N) :
    (a • u).2 = a.fst • u.2 + a.snd • u.1 := rfl

noncomputable instance : Module R[ε] (FormsIn N) where
  one_smul u := by ext <;> simp
  mul_smul a b u := by ext <;> simp [mul_smul, add_smul, add_assoc]
  smul_zero a := by ext <;> simp
  smul_add a u v := by ext <;> simp [add_add_add_comm]
  add_smul a b u := by ext <;> simp [add_smul, add_add_add_comm]
  zero_smul u := by ext <;> simp

instance [IsScalarTower k R N] : IsScalarTower k R[ε] (FormsIn N) where
  smul_assoc r a u := by ext <;> simp

/-- This is `zero_smul`, which is not found by unification for the zero of `R[ε]`. -/
@[simp] theorem zero_forms_smul (u : FormsIn N) : (0 : R[ε]) • u = 0 := zero_smul R[ε] u

/-- The inclusion `n ↦ n + ε 0` of the elements of form degree zero. -/
def incl : N →ₗ[R] FormsIn N := LinearMap.inl R N N

@[simp] theorem fst_incl (n : N) : (incl (R := R) n).1 = n := rfl

@[simp] theorem snd_incl (n : N) : (incl (R := R) n).2 = 0 := rfl

/-- The module `FormsIn N` is the extension of scalars of `N`. -/
theorem bijective_extMap_incl :
    Function.Bijective (extMap (A := R[ε]) (incl : N →ₗ[R] FormsIn N)) := by
  let inv (u : FormsIn N) : R[ε] ⊗[R] N := 1 ⊗ₜ u.1 + ε ⊗ₜ u.2
  refine Function.bijective_iff_has_inverse.2 ⟨inv, fun t ↦ ?_, fun u ↦ ?_⟩
  · induction t using TensorProduct.inductionOn with
    | tmul a n =>
      simp only [inv, extMap_tmul, fst_forms_smul, snd_forms_smul, fst_incl, snd_incl, smul_zero,
        zero_add]
      rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
      congr 1
      ext <;> simp
    | add s t hs ht =>
      rw [map_add]
      simp only [inv, fst_add, snd_add, TensorProduct.tmul_add]
      rw [add_add_add_comm]
      exact congrArg₂ (· + ·) hs ht
  · ext <;> simp [inv]

/-- The total degree of `m + ε n`. -/
def gr (𝒩 : ℤ → Submodule k N) : ℤ → Submodule k (FormsIn N) := prodGr 𝒩 fun i ↦ 𝒩 (i - 1)

theorem mem_gr {𝒩 : ℤ → Submodule k N} {i : ℤ} {u : FormsIn N} :
    u ∈ gr 𝒩 i ↔ u.1 ∈ 𝒩 i ∧ u.2 ∈ 𝒩 (i - 1) := .rfl

noncomputable instance (𝒩 : ℤ → Submodule k N) [Decomposition 𝒩] : Decomposition (gr 𝒩) :=
  have h := (isInternal_submodule_iff_iSupIndep_and_iSup_eq_top 𝒩).1 (Decomposition.isInternal 𝒩)
  have h' : IsInternal fun i ↦ 𝒩 (i - 1) :=
    (isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨h.1.comp (sub_left_injective (b := 1)),
        ((Equiv.subRight (1 : ℤ)).iSup_comp (g := 𝒩)).trans h.2⟩
  letI := h'.chooseDecomposition
  inferInstanceAs (Decomposition (prodGr 𝒩 fun i ↦ 𝒩 (i - 1)))

end FormsIn

variable [AddCommGroup N] [Module k N] [Module R N]
variable {δ : Derivation k R R}

/-- A connection along the derivation `δ` on a dg module over `R`: an operator `∇` of degree zero
which satisfies `∇ (r n) = (δ r) n + r ∇ n` and commutes with the differential. There is no
condition on the curvature, because `ε² = 0`. -/
structure Connection (δ : Derivation k R R) (𝓝 : DGModule (Cdga.ofComm k R) N) where
  /-- The operator `∇`. -/
  op : N →ₗ[k] N
  op_mem : ∀ {i n}, n ∈ 𝓝.gr i → op n ∈ 𝓝.gr i
  op_smul : ∀ (r : R) n, op (r • n) = δ r • n + r • op n
  op_d : ∀ n, op (𝓝.d n) = 𝓝.d (op n)

/-- The differential of a dg module over an algebra in degree zero is linear. -/
theorem d_smul_of_ofComm (𝓝 : DGModule (Cdga.ofComm k R) N) (r : R) (n : N) :
    𝓝.d (r • n) = r • 𝓝.d n := by
  simpa [Cdga.ofComm] using 𝓝.d_smul (Cdga.mem_ofComm_gr.2 (.inl rfl) : r ∈ _) n

/-- The total differential `d (m + ε n) = d m + ε (∇ m - d n)` of the forms with values in `𝓝`. -/
def Connection.totalD {𝓝 : DGModule (Cdga.ofComm k R) N} (C : Connection δ 𝓝) :
    FormsIn N →ₗ[k] FormsIn N where
  toFun u := .mk (𝓝.d u.1) (C.op u.1 - 𝓝.d u.2)
  map_add' u v := by ext <;> simp [add_sub_add_comm]
  map_smul' r u := by ext <;> simp [smul_sub]

@[simp]
theorem Connection.fst_totalD {𝓝 : DGModule (Cdga.ofComm k R) N} (C : Connection δ 𝓝)
    (u : FormsIn N) : (C.totalD u).1 = 𝓝.d u.1 := rfl

@[simp]
theorem Connection.snd_totalD {𝓝 : DGModule (Cdga.ofComm k R) N} (C : Connection δ 𝓝)
    (u : FormsIn N) : (C.totalD u).2 = C.op u.1 - 𝓝.d u.2 := rfl

/-- The dg module of forms with values in `𝓝`, with the total differential. -/
noncomputable def formsIn (𝓝 : DGModule (Cdga.ofComm k R) N) (C : Connection δ 𝓝) :
    DGModule (dolbeaultCdga δ) (FormsIn N) where
  gr := FormsIn.gr 𝓝.gr
  smul_mem {i j a u} ha hu := by
    have h (r : R) {l n} (hn : n ∈ 𝓝.gr l) : r • n ∈ 𝓝.gr l := by
      simpa using 𝓝.smul_mem (Cdga.mem_ofComm_gr.2 (.inl rfl) : r ∈ _) hn
    obtain ⟨h₁, h₂⟩ := FormsIn.mem_gr.1 hu
    rcases dolbeaultGr_cases ha with ⟨rfl, r, rfl⟩ | ⟨rfl, r, rfl⟩ | rfl
    · rw [zero_add]
      exact FormsIn.mem_gr.2 ⟨h r h₁, by simpa using h r h₂⟩
    · exact FormsIn.mem_gr.2 ⟨by simp, by simpa using h r h₁⟩
    · simp
  d := C.totalD
  d_mem {i u} hu := by
    obtain ⟨h₁, h₂⟩ := FormsIn.mem_gr.1 hu
    have h : 𝓝.d u.2 ∈ 𝓝.gr i := by simpa using 𝓝.d_mem h₂
    exact FormsIn.mem_gr.2 ⟨𝓝.d_mem h₁, by simpa using sub_mem (C.op_mem h₁) h⟩
  d_smul {i a} ha u := by
    rcases dolbeaultGr_cases ha with ⟨rfl, r, rfl⟩ | ⟨rfl, r, rfl⟩ | rfl <;>
      ext <;> simp [dolbeaultCdga_d, d_smul_of_ofComm, C.op_smul, smul_sub, add_sub_assoc]
  d_d u := by ext <;> simp [𝓝.d_d, C.op_d]

@[simp] theorem ofModule_d (n : N) : (DGModule.ofModule k R N).d n = 0 := rfl

/-- Every element of a module in degree zero has degree zero. -/
theorem mem_ofModule (n : N) : n ∈ (DGModule.ofModule k R N).gr 0 := mem_concGr.2 (.inl rfl)

end Modules

section Derivations

variable {k R S : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
variable [Algebra R S] [IsScalarTower k R S]

omit [Algebra k R] [IsScalarTower k R S] in
/-- A derivation of a localization is zero if it is zero on the given ring. -/
theorem derivation_eq_zero (f : R) [IsLocalization.Away f S] (D : Derivation k S S)
    (h : ∀ r, D (algebraMap R S r) = 0) (s : S) : D s = 0 := by
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj f s
  have hu : IsUnit (algebraMap R S f ^ n) := (IsLocalization.Away.algebraMap_isUnit f).pow n
  have h' := congr_arg D hr
  rw [h, D.leibniz, ← map_pow, h, smul_zero, zero_add, map_pow, smul_eq_mul] at h'
  exact hu.mul_right_eq_zero.1 h'

variable (S) in
/-- The homomorphism `r ↦ r + (D r) ε` to the dual numbers over a localization. -/
noncomputable def derivationHom (D : Derivation k R R) : R →+* S[ε] where
  toFun r := inl (algebraMap R S r) + inr (algebraMap R S (D r))
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' a b := by ext <;> simp [Algebra.smul_def]
  map_mul' a b := by ext <;> simp [Algebra.smul_def, mul_comm]

/-- The extension of the homomorphism `r ↦ r + (D r) ε` to the localization. -/
noncomputable def derivationLift (f : R) [IsLocalization.Away f S] (D : Derivation k R R) :
    S →+* S[ε] :=
  IsLocalization.Away.lift f (g := derivationHom S D) (isUnit_iff_isUnit_fst.2 (by
    simpa [derivationHom] using IsLocalization.Away.algebraMap_isUnit f))

omit [Algebra k S] [IsScalarTower k R S] in
theorem derivationLift_algebraMap (f : R) [IsLocalization.Away f S] (D : Derivation k R R) (r : R) :
    derivationLift (S := S) f D (algebraMap R S r) =
      inl (algebraMap R S r) + inr (algebraMap R S (D r)) :=
  IsLocalization.Away.lift_eq f _ r

omit [Algebra k S] [IsScalarTower k R S] in
theorem fst_derivationLift (f : R) [IsLocalization.Away f S] (D : Derivation k R R) (s : S) :
    (derivationLift (S := S) f D s).fst = s := by
  have h : (fstHom S S S).toRingHom.comp (derivationLift (S := S) f D) = .id S :=
    IsLocalization.ringHom_ext (.powers f) (RingHom.ext fun r ↦ by
      simp [derivationLift_algebraMap])
  exact RingHom.congr_fun h s

/-- **The extension of a derivation to a localization.** -/
noncomputable def localizedDerivation (f : R) [IsLocalization.Away f S] (D : Derivation k R R) :
    Derivation k S S :=
  .mk'
    { toFun s := (derivationLift (S := S) f D s).snd
      map_add' a b := by simp
      map_smul' c s := by
        rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply k R S,
          derivationLift_algebraMap]
        simp [← IsScalarTower.algebraMap_apply k R S, Algebra.smul_def] }
    fun a b ↦ by simp [fst_derivationLift, mul_comm]

theorem localizedDerivation_algebraMap (f : R) [IsLocalization.Away f S] (D : Derivation k R R)
    (r : R) : localizedDerivation (S := S) f D (algebraMap R S r) = algebraMap R S (D r) := by
  change (derivationLift (S := S) f D (algebraMap R S r)).snd = _
  simp [derivationLift_algebraMap, Algebra.smul_def]

/-- The extensions of commuting derivations commute. -/
theorem localizedDerivation_comm (f : R) [IsLocalization.Away f S] {D D' : Derivation k R R}
    (h : ∀ r, D (D' r) = D' (D r)) (s : S) :
    localizedDerivation (S := S) f D (localizedDerivation (S := S) f D' s) =
      localizedDerivation (S := S) f D' (localizedDerivation (S := S) f D s) := by
  have h' := derivation_eq_zero f
    ⁅localizedDerivation (S := S) f D, localizedDerivation (S := S) f D'⁆ (fun r ↦ by
      simp [Derivation.commutator_apply, localizedDerivation_algebraMap, h]) s
  rwa [Derivation.commutator_apply, sub_eq_zero] at h'

end Derivations

section Charts

open MvPolynomial

/-- The algebra `O = ℚ[x, y]`, with `x = X 0` and `y = X 1`. -/
abbrev Plane : Type := PlaneAlg ℚ

/-- The Lie algebroid `F` over `O` of the vector fields `f ∂ₓ` with `f` in the ideal `(x, y)`. -/
abbrev Fol : Type := xyIdeal ℚ

/-- The vector field `x ∂ₓ`. -/
noncomputable def genX : Fol := ⟨X 0, mem_xyIdeal.2 ⟨1, 0, by simp⟩⟩

/-- The vector field `y ∂ₓ`. -/
noncomputable def genY : Fol := ⟨X 1, mem_xyIdeal.2 ⟨0, 1, by simp⟩⟩

/-- An algebra `R` of functions of `x`, `y` and `z̄` with the derivations `∂/∂z̄` and `∂/∂x`. The
algebra `O = ℚ[x, y]` maps to the functions which do not depend on `z̄`. -/
structure Chart (R : Type) [CommRing R] [Algebra ℚ R] [Algebra Plane R] where
  /-- The derivation `∂/∂z̄`. -/
  dbar : Derivation ℚ R R
  /-- The derivation `∂/∂x`. -/
  dx : Derivation ℚ R R
  dbar_algebraMap : ∀ f : Plane, dbar (algebraMap Plane R f) = 0
  dx_algebraMap : ∀ f : Plane, dx (algebraMap Plane R f) = algebraMap Plane R (pderiv 0 f)
  dx_dbar : ∀ a, dx (dbar a) = dbar (dx a)

variable (R : Type) [CommRing R] [Algebra ℚ R] [Algebra Plane R]

/-- The relation `y · x ∂ₓ = x · y ∂ₓ`. -/
theorem tmul_genX_eq {A : Type} [Ring A] [Algebra Plane A] (a : A) :
    ((X 1 : Plane) • a) ⊗ₜ[Plane] genX = ((X 0 : Plane) • a) ⊗ₜ[Plane] genY := by
  rw [TensorProduct.smul_tmul, TensorProduct.smul_tmul]
  exact congr_arg _ (Subtype.ext (mul_comm _ _))

/-- The Koszul differential `h ↦ (-y h, x h)` over `R`. -/
noncomputable def koszul : R →ₗ[R] R × R :=
  LinearMap.toSpanSingleton R (R × R) (-algebraMap Plane R (X 1), algebraMap Plane R (X 0))

omit [Algebra ℚ R] in
variable {R} in
@[simp]
theorem koszul_apply (h : R) :
    koszul R h = (-(algebraMap Plane R (X 1) * h), algebraMap Plane R (X 0) * h) := by
  simp [koszul, mul_comm]

/-- The augmentation `(a, b) ↦ a ⊗ x ∂ₓ + b ⊗ y ∂ₓ` over `R`. -/
noncomputable def augmentation : R × R →ₗ[R] R ⊗[Plane] Fol where
  toFun u := u.1 ⊗ₜ genX + u.2 ⊗ₜ genY
  map_add' u v := by simp only [Prod.fst_add, Prod.snd_add, TensorProduct.add_tmul]; abel
  map_smul' r u := by simp [TensorProduct.smul_tmul']

omit [Algebra ℚ R] in
variable {R} in
theorem augmentation_apply (u : R × R) :
    augmentation R u = u.1 ⊗ₜ genX + u.2 ⊗ₜ genY := rfl

omit [Algebra ℚ R] in
theorem augmentation_surjective : Function.Surjective (augmentation R) := fun t ↦ by
  induction t using TensorProduct.inductionOn with
  | tmul r f =>
    obtain ⟨a, b, h⟩ := mem_xyIdeal.1 f.2
    have h' : f = a • genX + b • genY := Subtype.ext h.symm
    exact ⟨(a • r, b • r), by
      rw [augmentation_apply, h', TensorProduct.tmul_add, TensorProduct.smul_tmul,
        TensorProduct.smul_tmul]⟩
  | add s t hs ht =>
    obtain ⟨u, rfl⟩ := hs
    obtain ⟨v, rfl⟩ := ht
    exact ⟨u + v, map_add _ _ _⟩

/-- The map `R ⊗ O² → R²`. -/
noncomputable def tensorPair : R ⊗[Plane] (Plane × Plane) →ₗ[Plane] R × R :=
  TensorProduct.lift (LinearMap.mk₂ Plane (fun r u ↦ (u.1 • r, u.2 • r))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp [smul_smul, mul_comm])
    (fun _ _ _ ↦ by simp [add_smul]) (fun _ _ _ ↦ by simp [mul_smul]))

omit [Algebra ℚ R] in
/-- The Koszul complex over `R` is exact if `R` is flat over `O`. -/
theorem exact_koszul_augmentation [Module.Flat Plane R] :
    Function.Exact (koszul R) (augmentation R) := fun u ↦ by
  constructor
  · intro h
    have H := Module.Flat.lTensor_exact R (exact_xyKoszul_xyAug (k := ℚ))
    obtain ⟨s, hs⟩ := (H (u.1 ⊗ₜ (1, 0) + u.2 ⊗ₜ (0, 1))).1 (by
      have hx : xyAug ℚ (1, 0) = genX := Subtype.ext (by simp [coe_xyAug, genX])
      have hy : xyAug ℚ (0, 1) = genY := Subtype.ext (by simp [coe_xyAug, genY])
      rw [map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, hx, hy]
      exact h)
    obtain ⟨r, rfl⟩ := (TensorProduct.rid Plane R).symm.surjective s
    refine ⟨r, ?_⟩
    have h' := congr_arg (tensorPair R) hs
    simp only [TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul, xyKoszul_apply, map_add,
      tensorPair, TensorProduct.lift.tmul, LinearMap.mk₂_apply] at h'
    simpa [Algebra.smul_def] using h'
  · rintro ⟨h, rfl⟩
    rw [koszul_apply, augmentation_apply, TensorProduct.neg_tmul, ← Algebra.smul_def,
      ← Algebra.smul_def, tmul_genX_eq, neg_add_cancel]

omit [Algebra ℚ R] in
theorem koszul_injective [Module.Flat Plane R] : Function.Injective (koszul R) := by
  refine (injective_iff_map_eq_zero _).2 fun r hr ↦ ?_
  have H := Module.Flat.lTensor_preserves_injective_linearMap (M := R) (xyKoszul ℚ)
    xyKoszul_injective
  refine (TensorProduct.rid Plane R).symm.injective (H ?_)
  rw [koszul_apply, Prod.mk_eq_zero, neg_eq_zero, ← Algebra.smul_def, ← Algebra.smul_def] at hr
  have h : ((-(X 1 * 1), X 0 * 1) : Plane × Plane) =
      -((X 1 : Plane) • ((1, 0) : Plane × Plane)) + (X 0 : Plane) • ((0, 1) : Plane × Plane) := by
    simp
  rw [TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul, xyKoszul_apply, h,
    TensorProduct.tmul_add, TensorProduct.tmul_neg, TensorProduct.tmul_smul,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', hr.1, hr.2]
  simp

/-- The map `R ⊗ F → R[ε] ⊗ F`. -/
noncomputable def inclTarget : R ⊗[Plane] Fol →ₗ[R] R[ε] ⊗[Plane] Fol :=
  TensorProduct.AlgebraTensorModule.map (Algebra.linearMap R R[ε]) LinearMap.id

omit [Algebra ℚ R] in
variable {R} in
theorem inclTarget_tmul (r : R) (f : Fol) :
    inclTarget R (r ⊗ₜ f) = (inl r : R[ε]) ⊗ₜ f := rfl

omit [Algebra ℚ R] in
theorem bijective_inclTarget : Function.Bijective (extMap (A := R[ε]) (inclTarget R)) := by
  have h (t) : extMap (A := R[ε]) (inclTarget R) t =
      AlgebraTensorModule.cancelBaseChange Plane R R R[ε] Fol t := by
    induction t using TensorProduct.inductionOn with
    | tmul a t =>
      induction t using TensorProduct.inductionOn with
      | tmul r f =>
        rw [extMap_tmul, inclTarget_tmul, AlgebraTensorModule.cancelBaseChange_tmul,
          TensorProduct.smul_tmul']
        congr 1
        ext <;> simp [mul_comm]
      | add s t hs ht => rw [TensorProduct.tmul_add, map_add, map_add, hs, ht]
    | add s t hs ht => rw [map_add, map_add, hs, ht]
  exact (funext h : ⇑(extMap (A := R[ε]) (inclTarget R)) = _) ▸ LinearEquiv.bijective _

variable {R} [IsScalarTower ℚ Plane R]

namespace Chart

variable (C : Chart R)

/-- The dg algebra `R[ε]` of forms, with `ε = dz̄` and `d a = (∂a/∂z̄) ε`. -/
noncomputable abbrev forms : Cdga ℚ R[ε] := dolbeaultCdga C.dbar

omit [IsScalarTower ℚ Plane R] in
/-- The functions of `x` and `y` are closed. -/
theorem isClosedBase : C.forms.IsClosedBase Plane where
  algebraMap_mem _ := mem_dolbeaultGr.2 ⟨.inl rfl, .inr rfl⟩
  d_algebraMap f := by
    rw [dolbeaultCdga_d]
    exact (congr_arg inr (C.dbar_algebraMap f)).trans (inr_zero R)

/-- The action of the vector fields `f ∂ₓ` on the forms, `a + b ε ↦ f (∂a/∂x) + f (∂b/∂x) ε`. -/
noncomputable def action : (xyAlgebroid ℚ).FormAction C.forms where
  act := LinearMap.mk₂ ℚ
    (fun u a ↦ (u : Plane) • (inl (C.dx a.fst) + inr (C.dx a.snd) : R[ε]))
    (fun u u' a ↦ by rw [Submodule.coe_add, add_smul])
    (fun r u a ↦ by rw [Submodule.coe_smul_of_tower, smul_assoc])
    (fun u a a' ↦ by ext <;> simp) (fun r u a ↦ by ext <;> simp [smul_comm r])
  act_mem u {i a} ha := by
    obtain ⟨h₀, h₁⟩ := mem_dolbeaultGr.1 ha
    exact mem_dolbeaultGr.2
      ⟨h₀.imp_right fun h ↦ by simp [h], h₁.imp_right fun h ↦ by simp [h]⟩
  act_mul u a b := by
    ext
    · simp [Algebra.smul_def]
      ring
    · simp [Algebra.smul_def]
      ring
  act_smul f u a := by
    simp only [LinearMap.mk₂_apply, Submodule.coe_smul, smul_eq_mul, mul_smul]
  act_algebraMap u f := by
    ext
    · simp [algebraMap_eq_inl', C.dx_algebraMap, xyAlgebroid_anchor, Algebra.smul_def]
    · simp [algebraMap_eq_inl']
  act_bracket u v a := by
    ext
    · simp [Algebra.smul_def, coe_xyAlgebroid_bracket, C.dx_algebraMap]
      ring
    · simp [Algebra.smul_def, coe_xyAlgebroid_bracket, C.dx_algebraMap]
      ring
  act_d u a := by
    ext
    · simp [dolbeaultCdga_d]
    · simp [dolbeaultCdga_d, Algebra.smul_def, C.dx_dbar, C.dbar_algebraMap]

omit [IsScalarTower ℚ Plane R] in
theorem action_act (u : Fol) (a : R[ε]) :
    C.action.act u a = (u : Plane) • (inl (C.dx a.fst) + inr (C.dx a.snd) : R[ε]) := rfl

/-- The target `𝓛 = R[ε] ⊗ F`. -/
noncomputable abbrev target : DGModule C.forms (R[ε] ⊗[Plane] Fol) :=
  (DGModule.ofModule ℚ Plane Fol).dolbeault C.isClosedBase

/-- The dg Lie algebroid of the vector fields `f ∂ₓ`, where `f` is a form with values in
`(x, y)`. -/
noncomputable abbrev vectorFields : DGLieAlgebroid C.target :=
  (xyAlgebroid ℚ).dolbeault C.isClosedBase C.action

omit [IsScalarTower ℚ Plane R] in
/-- The differential of the target, `d (a ⊗ f) = d a ⊗ f`. -/
theorem target_d_tmul (a : R[ε]) (f : Fol) :
    C.target.d (a ⊗ₜ f) = (inr (C.dbar a.fst) : R[ε]) ⊗ₜ f := by
  have h₀ := (DGModule.ofModule ℚ Plane Fol).dolbeault_d_tmul C.isClosedBase
    (show (inl a.fst : R[ε]) ∈ C.forms.gr 0 from mem_dolbeaultGr.2 ⟨.inl rfl, .inr rfl⟩) f
  have h₁ := (DGModule.ofModule ℚ Plane Fol).dolbeault_d_tmul C.isClosedBase
    (show (inr a.snd : R[ε]) ∈ C.forms.gr 1 from mem_dolbeaultGr.2 ⟨.inr rfl, .inl rfl⟩) f
  rw [ofModule_d, TensorProduct.tmul_zero, smul_zero, add_zero, dolbeaultCdga_d] at h₀ h₁
  conv_lhs => rw [← inl_fst_add_inr_snd_eq a, TensorProduct.add_tmul, map_add, h₀, h₁]
  simp

/-- The connection `(h, a, b) ↦ (∂h - c y h, ∂a - c y a, ∂b + c x a)` on the Koszul complex, where
`∂ = ∂/∂z̄`. It is the sum of `∂` and `d₀ σ + σ d₀`, where `d₀` is the Koszul differential and
`σ (h, a, b) = (c a, 0, 0)`. Therefore it commutes with `d₀`. -/
noncomputable def connection (c : R) : Connection C.dbar (DGModule.twoTerm ℚ (koszul R)) where
  op :=
    { toFun u := (C.dbar u.1 - c * algebraMap Plane R (X 1) * u.1,
        C.dbar u.2.1 - c * algebraMap Plane R (X 1) * u.2.1,
        C.dbar u.2.2 + c * algebraMap Plane R (X 0) * u.2.1)
      map_add' u v := by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
      map_smul' r u := by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [smul_sub] }
  op_mem {i u} hu := by
    obtain ⟨h₁, h₂⟩ := mem_twoTermGr.1 hu
    exact mem_twoTermGr.2 ⟨h₁.imp_right fun h ↦ by simp [h], h₂.imp_right fun h ↦ by simp [h]⟩
  op_smul r u := by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  op_d u := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [C.dbar_algebraMap] <;> ring

/-- The forms with values in the Koszul complex over `R`, with the total differential given by the
connection for `c`. -/
noncomputable abbrev source (c : R) : DGModule C.forms (FormsIn (R × R × R)) :=
  formsIn _ (C.connection c)

end Chart

end Charts

section Resolution

open MvPolynomial

variable {R : Type} [CommRing R] [Algebra ℚ R] [Algebra Plane R]

variable (R) in
/-- The map of the resolution, `(h, a, b) ↦ a ⊗ x ∂ₓ + b ⊗ y ∂ₓ` with forms `h`, `a`, `b`. -/
noncomputable def resolutionMap : FormsIn (R × R × R) →ₗ[R[ε]] R[ε] ⊗[Plane] Fol where
  toFun u := (inl u.1.2.1 + inr u.2.2.1 : R[ε]) ⊗ₜ genX + (inl u.1.2.2 + inr u.2.2.2 : R[ε]) ⊗ₜ genY
  map_add' u v := by
    simp only [FormsIn.fst_add, FormsIn.snd_add, Prod.fst_add, Prod.snd_add, inl_add, inr_add,
      TensorProduct.add_tmul]
    abel
  map_smul' a u := by
    rw [RingHom.id_apply, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    congr 2 <;> ext <;> simp [mul_comm, add_comm]

omit [Algebra ℚ R] in
theorem resolutionMap_apply (u : FormsIn (R × R × R)) : resolutionMap R u =
    (inl u.1.2.1 + inr u.2.2.1 : R[ε]) ⊗ₜ genX + (inl u.1.2.2 + inr u.2.2.2 : R[ε]) ⊗ₜ genY := rfl

variable [IsScalarTower ℚ Plane R] (C : Chart R)

omit [IsScalarTower ℚ Plane R] in
/-- The map of the resolution commutes with the differentials. -/
theorem Chart.resolutionMap_d (c : R) (u : FormsIn (R × R × R)) :
    resolutionMap R ((C.source c).d u) = C.target.d (resolutionMap R u) := by
  have h₁ := tmul_genX_eq (inl u.1.1 : R[ε])
  have h₂ := tmul_genX_eq (inr (c * u.1.2.1 - u.2.1) : R[ε])
  rw [resolutionMap_apply, resolutionMap_apply, map_add, C.target_d_tmul, C.target_d_tmul]
  have hx : (inl ((C.source c).d u).1.2.1 + inr ((C.source c).d u).2.2.1 : R[ε]) =
      inr (C.dbar u.1.2.1) - (X 1 : Plane) • inl u.1.1 -
        (X 1 : Plane) • inr (c * u.1.2.1 - u.2.1) := by
    ext
    · simp [formsIn, Algebra.smul_def]
    · simp [formsIn, connection, Algebra.smul_def]
      ring
  have hy : (inl ((C.source c).d u).1.2.2 + inr ((C.source c).d u).2.2.2 : R[ε]) =
      inr (C.dbar u.1.2.2) + (X 0 : Plane) • inl u.1.1 +
        (X 0 : Plane) • inr (c * u.1.2.1 - u.2.1) := by
    ext
    · simp [formsIn, Algebra.smul_def]
    · simp [formsIn, connection, Algebra.smul_def]
      ring
  rw [hx, hy, TensorProduct.sub_tmul, TensorProduct.sub_tmul, h₁, h₂, TensorProduct.add_tmul,
    TensorProduct.add_tmul]
  simp only [fst_add, fst_inl, fst_inr, add_zero]
  abel

/-- **The global model.** The Koszul complex over `R` with coefficients in the forms, whose total
differential contains the connection for `c`, is an adapted resolution of `R[ε] ⊗ F`. -/
noncomputable def Chart.resolution [Module.Flat Plane R] (c : R) :
    AdaptedResolution R (R × R × R) (R ⊗[Plane] Fol) 0 (C.source c) C.target :=
  let S : AdaptedResolution R (R × R × R) (R ⊗[Plane] Fol) 0 (DGModule.twoTerm ℚ (koszul R))
    (DGModule.ofModule ℚ R (R ⊗[Plane] Fol)) := .ofExact ℚ (koszul R) (augmentation R)
      (koszul_injective R) (exact_koszul_augmentation R) (augmentation_surjective R)
  { r := S.r
    gr := S.gr
    gr_eq_bot := S.gr_eq_bot
    projective := S.projective
    incV := FormsIn.incl
    incV_mem := fun hv ↦ FormsIn.mem_gr.2 ⟨S.incV_mem hv, zero_mem _⟩
    bijective_incV := FormsIn.bijective_extMap_incl
    incL := inclTarget R
    incL_mem := fun l ↦ by
      induction l using TensorProduct.inductionOn with
      | tmul r f =>
        exact (DGModule.ofModule ℚ Plane Fol).tmul_mem_dolbeault C.isClosedBase (i := 0) (j := 0)
          (mem_dolbeaultGr.2 ⟨.inl rfl, .inr rfl⟩) (mem_ofModule f)
      | add s t hs ht => rw [map_add]; exact add_mem hs ht
    bijective_incL := bijective_inclTarget R
    d₀ := S.d₀
    d₀_mem := S.d₀_mem
    d_incV := fun v ↦ Submodule.subset_span ⟨1, one_pos, ε, mem_dolbeaultGr.2 ⟨.inr rfl, .inl rfl⟩,
      FormsIn.incl (R := R) ((C.connection c).op v), by
        ext1
        · simp [formsIn, S, AdaptedResolution.ofExact]
        · simp [formsIn]⟩
    p₀ := S.p₀
    p₀_eq_zero := S.p₀_eq_zero
    p₀_surjective := S.p₀_surjective
    p₀_d₀ := S.p₀_d₀
    exact_p₀ := S.exact_p₀
    d₀_d₀ := S.d₀_d₀
    exact_d₀ := S.exact_d₀
    p := resolutionMap R
    p_incV := fun v ↦ by
      change resolutionMap R (FormsIn.incl (R := R) v) = inclTarget R (augmentation R v.2)
      simp [resolutionMap_apply, augmentation_apply, inclTarget_tmul]
    p_d := C.resolutionMap_d c }

end Resolution

section Restriction

open MvPolynomial

/-- A criterion for base change: `𝓔 = A ⊗ V` and `𝓔' = A' ⊗ V'` with `V' = A₀' ⊗ V`. -/
theorem isBaseChange_of_equiv {k A A' E E' A₀ A₀' V V' : Type*} [CommRing k] [Ring A] [Algebra k A]
    [Ring A'] [Algebra k A'] {𝓐 : Cdga k A} {𝓐' : Cdga k A'} {φ : CdgaHom 𝓐 𝓐'}
    [AddCommGroup E] [Module k E] [Module A E] [IsScalarTower k A E]
    [AddCommGroup E'] [Module k E'] [Module A' E'] [IsScalarTower k A' E']
    [CommRing A₀] [Algebra k A₀] [Algebra A₀ A] [IsScalarTower k A₀ A]
    [CommRing A₀'] [Algebra k A₀'] [Algebra A₀' A'] [IsScalarTower k A₀' A'] [Algebra A₀ A₀']
    [Module A₀ E] [IsScalarTower A₀ A E] [Module A₀' E'] [IsScalarTower A₀' A' E']
    [AddCommGroup V] [Module A₀ V] [AddCommGroup V'] [Module A₀' V']
    (hφ : ∀ r : A₀, φ.toAlgHom (algebraMap A₀ A r) = algebraMap A₀' A' (algebraMap A₀ A₀' r))
    {𝓔 : GrModule 𝓐 E} {𝓔' : GrModule 𝓐' E'} {j : E →ₗ[k] E'} (hj : IsSemilinear φ 𝓔 𝓔' j)
    {inc : V →ₗ[A₀] E} (hinc : Function.Bijective (extMap (A := A) inc))
    {inc' : V' →ₗ[A₀'] E'} (hinc' : Function.Bijective (extMap (A := A') inc'))
    (e : A₀' ⊗[A₀] V ≃ₗ[A₀'] V') (he : ∀ r v, inc' (e (r ⊗ₜ v)) = r • j (inc v)) :
    IsBaseChange φ 𝓔 𝓔' j :=
  .of_extMap hφ hj hinc.2 (inc' := inc' ∘ₗ e.toLinearMap) he (by
    have h : extMap (A := A') (inc' ∘ₗ e.toLinearMap) =
        extMap (A := A') inc' ∘ₗ (e.lTensor A').toLinearMap :=
      TensorProduct.ext' fun _ _ ↦ rfl
    rw [h]
    exact hinc'.comp (LinearEquiv.bijective _))

variable {R R' : Type} [CommRing R] [Algebra ℚ R] [Algebra Plane R] [IsScalarTower ℚ Plane R]
variable [CommRing R'] [Algebra ℚ R'] [Algebra Plane R'] [IsScalarTower ℚ Plane R']
variable [Algebra R R'] [IsScalarTower Plane R R']

variable (R R') in
/-- The homomorphism `R[ε] → R'[ε]` given by `R → R'`. -/
noncomputable def restrictHom : R[ε] →ₐ[Plane] R'[ε] where
  toFun a := inl (algebraMap R R' a.fst) + inr (algebraMap R R' a.snd)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [Algebra.smul_def]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [Algebra.smul_def]
  commutes' f := by
    ext
    · simp [algebraMap_eq_inl', ← IsScalarTower.algebraMap_apply Plane R R']
    · simp [algebraMap_eq_inl']

omit [Algebra ℚ R] [IsScalarTower ℚ Plane R] [Algebra ℚ R'] [IsScalarTower ℚ Plane R'] in
@[simp]
theorem fst_restrictHom (a : R[ε]) : (restrictHom R R' a).fst = algebraMap R R' a.fst := by
  simp [restrictHom]

omit [Algebra ℚ R] [IsScalarTower ℚ Plane R] [Algebra ℚ R'] [IsScalarTower ℚ Plane R'] in
@[simp]
theorem snd_restrictHom (a : R[ε]) : (restrictHom R R' a).snd = algebraMap R R' a.snd := by
  simp [restrictHom, Algebra.smul_def]

/-- The derivations of `R'` extend those of `R`. -/
structure IsRestriction (C : Chart R) (C' : Chart R') : Prop where
  dbar_algebraMap : ∀ a, C'.dbar (algebraMap R R' a) = algebraMap R R' (C.dbar a)
  dx_algebraMap : ∀ a, C'.dx (algebraMap R R' a) = algebraMap R R' (C.dx a)

variable {C : Chart R} {C' : Chart R'}

/-- **The restriction** `φ : R[ε] → R'[ε]` as a homomorphism of dg algebras. -/
noncomputable def IsRestriction.hom (H : IsRestriction C C') : CdgaHom C.forms C'.forms where
  toAlgHom := (restrictHom R R').restrictScalars ℚ
  map_mem {i a} ha := by
    obtain ⟨h₀, h₁⟩ := mem_dolbeaultGr.1 ha
    exact mem_dolbeaultGr.2
      ⟨h₀.imp_right fun h ↦ by simp [h], h₁.imp_right fun h ↦ by simp [h]⟩
  map_d a := by ext <;> simp [dolbeaultCdga_d, H.dbar_algebraMap, Algebra.smul_def]

omit [IsScalarTower ℚ Plane R] [IsScalarTower ℚ Plane R'] in
theorem IsRestriction.hom_apply (H : IsRestriction C C') (a : R[ε]) :
    H.hom.toAlgHom a = restrictHom R R' a := rfl

omit [IsScalarTower ℚ Plane R] [IsScalarTower ℚ Plane R'] in
theorem IsRestriction.restrictHom_mem (H : IsRestriction C C') {i : ℤ} {a : R[ε]}
    (ha : a ∈ C.forms.gr i) : restrictHom R R' a ∈ C'.forms.gr i := H.hom.map_mem ha

omit [IsScalarTower ℚ Plane R] [IsScalarTower ℚ Plane R'] in
theorem IsRestriction.hom_algebraMap (H : IsRestriction C C') (r : R) :
    H.hom.toAlgHom (algebraMap R R[ε] r) = algebraMap R' R'[ε] (algebraMap R R' r) := by
  rw [H.hom_apply]
  ext <;> simp [algebraMap_eq_inl]

variable (R R') in
/-- The restriction `φ ⊗ 1` of the target. -/
noncomputable def restrictTarget : R[ε] ⊗[Plane] Fol →ₗ[ℚ] R'[ε] ⊗[Plane] Fol :=
  (LinearMap.rTensor Fol (restrictHom R R').toLinearMap).restrictScalars ℚ

omit [IsScalarTower ℚ Plane R] [IsScalarTower ℚ Plane R'] in
theorem restrictTarget_tmul (a : R[ε]) (f : Fol) :
    restrictTarget R R' (a ⊗ₜ f) = restrictHom R R' a ⊗ₜ f := rfl

omit [IsScalarTower ℚ Plane R] in
/-- Induction for the elements of the target: it is enough to consider `α ⊗ f` with `α`
homogeneous. -/
theorem Chart.target_induction (C : Chart R) {P : R[ε] ⊗[Plane] Fol → Prop}
    (add : ∀ s t, P s → P t → P (s + t))
    (tmul : ∀ (i : ℤ) (α : R[ε]), α ∈ C.forms.gr i → ∀ f, P (α ⊗ₜ f)) (t) : P t := by
  induction t using TensorProduct.inductionOn with
  | tmul a f =>
    rw [← inl_fst_add_inr_snd_eq a, TensorProduct.add_tmul]
    exact add _ _ (tmul 0 _ (mem_dolbeaultGr.2 ⟨.inl rfl, .inr rfl⟩) f)
      (tmul 1 _ (mem_dolbeaultGr.2 ⟨.inr rfl, .inl rfl⟩) f)
  | add s t hs ht => exact add s t hs ht

omit [IsScalarTower ℚ Plane R] [IsScalarTower ℚ Plane R'] in
theorem IsRestriction.isSemilinear_target (H : IsRestriction C C') :
    IsSemilinear H.hom C.target.toGrModule C'.target.toGrModule (restrictTarget R R') where
  map_mem i t ht := by
    have key (t : R[ε] ⊗[Plane] Fol) (n : ℤ) :
        restrictTarget R R' (decompose C.target.gr t n : R[ε] ⊗[Plane] Fol) =
          decompose C'.target.gr (restrictTarget R R' t) n := by
      induction t using C.target_induction with
      | add s t hs ht =>
        simp only [decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add, hs, ht]
      | tmul i α hα f =>
        have h := (DGModule.ofModule ℚ Plane Fol).tmul_mem_dolbeault C.isClosedBase hα
          (mem_ofModule f)
        have h' := (DGModule.ofModule ℚ Plane Fol).tmul_mem_dolbeault C'.isClosedBase
          (H.restrictHom_mem hα) (mem_ofModule f)
        rw [restrictTarget_tmul]
        by_cases hn : i + 0 = n
        · subst hn
          rw [decompose_of_mem_same _ h, decompose_of_mem_same _ h', restrictTarget_tmul]
        · rw [decompose_of_mem_ne _ h hn, map_zero]
          exact (decompose_of_mem_ne _ h' hn).symm
    have h := key t i
    rw [decompose_of_mem_same _ ht] at h
    rw [h]
    exact SetLike.coe_mem _
  map_smul a t := by
    induction t using TensorProduct.inductionOn with
    | tmul b f =>
      rw [TensorProduct.smul_tmul', restrictTarget_tmul, restrictTarget_tmul,
        TensorProduct.smul_tmul', smul_eq_mul, map_mul]
      rfl
    | add s t hs ht => rw [smul_add, map_add, map_add, smul_add, hs, ht]

omit [IsScalarTower ℚ Plane R] [IsScalarTower ℚ Plane R'] in
/-- The target over `R'` is the base change of the target over `R`. -/
theorem IsRestriction.isBaseChange_target (H : IsRestriction C C') :
    IsBaseChange H.hom C.target.toGrModule C'.target.toGrModule (restrictTarget R R') :=
  isBaseChange_of_equiv H.hom_algebraMap H.isSemilinear_target (bijective_inclTarget R)
    (bijective_inclTarget R') (AlgebraTensorModule.cancelBaseChange Plane R R' R' Fol) fun r t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul s f =>
        rw [AlgebraTensorModule.cancelBaseChange_tmul, inclTarget_tmul, inclTarget_tmul,
          restrictTarget_tmul, TensorProduct.smul_tmul']
        congr 1
        ext <;> simp [Algebra.smul_def, mul_comm]
      | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, smul_add, hs, ht]

omit [IsScalarTower ℚ Plane R] [IsScalarTower ℚ Plane R'] in
theorem IsRestriction.restrictTarget_d (H : IsRestriction C C') (t : R[ε] ⊗[Plane] Fol) :
    restrictTarget R R' (C.target.d t) = C'.target.d (restrictTarget R R' t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a f =>
    rw [C.target_d_tmul, restrictTarget_tmul, restrictTarget_tmul, C'.target_d_tmul]
    congr 1
    ext <;> simp [H.dbar_algebraMap, Algebra.smul_def]
  | add s t hs ht => simp only [map_add, hs, ht]

omit [IsScalarTower ℚ Plane R] [IsScalarTower ℚ Plane R'] in
/-- The restriction commutes with the action of the vector fields. -/
theorem IsRestriction.restrictHom_action (H : IsRestriction C C') (u : Fol) (a : R[ε]) :
    restrictHom R R' (C.action.act u a) = C'.action.act u (restrictHom R R' a) := by
  rw [C.action_act, C'.action_act, map_smul]
  congr 1
  ext <;> simp [H.dx_algebraMap, Algebra.smul_def]

omit [IsScalarTower ℚ Plane R] [IsScalarTower ℚ Plane R'] in
theorem IsRestriction.restrictTarget_bracket (H : IsRestriction C C') (s t : R[ε] ⊗[Plane] Fol) :
    restrictTarget R R' (C.vectorFields.bracket s t) =
      C'.vectorFields.bracket (restrictTarget R R' s) (restrictTarget R R' t) := by
  induction s using C.target_induction with
  | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']
  | tmul i α hα u =>
    induction t using C.target_induction with
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul j β hβ v =>
      rw [restrictTarget_tmul, restrictTarget_tmul,
        DGLieAlgebroid.dolbeault_bracket_tmul _ _ hα hβ,
        DGLieAlgebroid.dolbeault_bracket_tmul _ _ (H.restrictHom_mem hα) (H.restrictHom_mem hβ),
        map_sub, map_add, map_units_smul, restrictTarget_tmul, restrictTarget_tmul,
        restrictTarget_tmul]
      simp only [map_mul, H.restrictHom_action]

omit [IsScalarTower ℚ Plane R] [IsScalarTower ℚ Plane R'] in
theorem IsRestriction.restrictTarget_anchor (H : IsRestriction C C') (t : R[ε] ⊗[Plane] Fol)
    (a : R[ε]) : H.hom.toAlgHom (C.vectorFields.anchor t a) =
      C'.vectorFields.anchor (restrictTarget R R' t) (H.hom.toAlgHom a) := by
  induction t using TensorProduct.inductionOn with
  | tmul α u =>
    rw [restrictTarget_tmul, DGLieAlgebroid.dolbeault_anchor_tmul,
      DGLieAlgebroid.dolbeault_anchor_tmul, map_mul, H.hom_apply, H.hom_apply, H.hom_apply,
      H.restrictHom_action]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

end Restriction

section SourceRestriction

open MvPolynomial

variable {R R' : Type} [CommRing R] [Algebra ℚ R] [Algebra Plane R] [IsScalarTower ℚ Plane R]
variable [CommRing R'] [Algebra ℚ R'] [Algebra Plane R'] [IsScalarTower ℚ Plane R']
variable [Algebra R R'] [IsScalarTower Plane R R']

variable (R R') in
/-- The map `R → R'` as a linear map over `ℚ`. -/
noncomputable def restrictFun : R →ₗ[ℚ] R' :=
  ((IsScalarTower.toAlgHom Plane R R').restrictScalars ℚ).toLinearMap

theorem restrictFun_apply (r : R) : restrictFun R R' r = algebraMap R R' r := rfl

variable (R R') in
/-- The restriction of the elements of the Koszul complex, `R³ → R'³`. -/
noncomputable def restrictTriple : R × R × R →ₗ[ℚ] R' × R' × R' :=
  (restrictFun R R').prodMap ((restrictFun R R').prodMap (restrictFun R R'))

@[simp]
theorem restrictTriple_apply (v : R × R × R) : restrictTriple R R' v =
    (algebraMap R R' v.1, algebraMap R R' v.2.1, algebraMap R R' v.2.2) := rfl

variable (R R') in
/-- **The restriction of the resolution**, `𝓔 → 𝓔'`. -/
noncomputable def restrictSource : FormsIn (R × R × R) →ₗ[ℚ] FormsIn (R' × R' × R') where
  toFun u := .mk (restrictTriple R R' u.1) (restrictTriple R R' u.2)
  map_add' _ _ := FormsIn.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' _ _ := FormsIn.ext (map_smul _ _ _) (map_smul _ _ _)

@[simp]
theorem fst_restrictSource (u : FormsIn (R × R × R)) :
    (restrictSource R R' u).1 = restrictTriple R R' u.1 := rfl

@[simp]
theorem snd_restrictSource (u : FormsIn (R × R × R)) :
    (restrictSource R R' u).2 = restrictTriple R R' u.2 := rfl

theorem restrictTriple_mem {i : ℤ} {v : R × R × R} (hv : v ∈ twoTermGr ℚ R (R × R) i) :
    restrictTriple R R' v ∈ twoTermGr ℚ R' (R' × R') i := by
  obtain ⟨h₁, h₂⟩ := mem_twoTermGr.1 hv
  exact mem_twoTermGr.2 ⟨h₁.imp_right fun h ↦ by simp [h], h₂.imp_right fun h ↦ by simp [h]⟩

variable {C : Chart R} {C' : Chart R'}

theorem IsRestriction.isSemilinear_source (H : IsRestriction C C') (c : R) :
    IsSemilinear H.hom (C.source c).toGrModule (C'.source (algebraMap R R' c)).toGrModule
      (restrictSource R R') where
  map_mem i u hu := by
    obtain ⟨h₁, h₂⟩ := FormsIn.mem_gr.1 hu
    exact FormsIn.mem_gr.2 ⟨restrictTriple_mem h₁, restrictTriple_mem h₂⟩
  map_smul a u := by
    ext1
    · simp [H.hom_apply, Algebra.smul_def]
    · simp [H.hom_apply, Algebra.smul_def]

variable (R R') in
/-- The isomorphism `R' ⊗ R³ ≃ R'³`. -/
noncomputable def tripleEquiv : R' ⊗[R] (R × R × R) ≃ₗ[R'] R' × R' × R' :=
  TensorProduct.prodRight R R' R' R (R × R) ≪≫ₗ
    (AlgebraTensorModule.rid R R' R').prodCongr (TensorProduct.prodRight R R' R' R R ≪≫ₗ
      (AlgebraTensorModule.rid R R' R').prodCongr (AlgebraTensorModule.rid R R' R'))

omit [Algebra ℚ R] [Algebra Plane R] [IsScalarTower ℚ Plane R] [Algebra ℚ R'] [Algebra Plane R']
  [IsScalarTower ℚ Plane R'] [IsScalarTower Plane R R'] in
theorem tripleEquiv_tmul (r : R') (v : R × R × R) :
    tripleEquiv R R' (r ⊗ₜ v) = (v.1 • r, v.2.1 • r, v.2.2 • r) := rfl

/-- The Koszul complex over `R'` is the base change of the Koszul complex over `R`. -/
theorem IsRestriction.isBaseChange_source (H : IsRestriction C C') (c : R) :
    IsBaseChange H.hom (C.source c).toGrModule (C'.source (algebraMap R R' c)).toGrModule
      (restrictSource R R') :=
  isBaseChange_of_equiv H.hom_algebraMap (H.isSemilinear_source c) FormsIn.bijective_extMap_incl
    FormsIn.bijective_extMap_incl (tripleEquiv R R') fun r v ↦ by
      rw [tripleEquiv_tmul]
      ext1
      · simp [Algebra.smul_def, mul_comm]
      · simp only [FormsIn.snd_incl, FormsIn.snd_smul, snd_restrictSource, map_zero, smul_zero]

theorem IsRestriction.restrictSource_d (H : IsRestriction C C') (c : R) (u : FormsIn (R × R × R)) :
    restrictSource R R' ((C.source c).d u) =
      (C'.source (algebraMap R R' c)).d (restrictSource R R' u) := by
  ext1
  · simp [formsIn, ← IsScalarTower.algebraMap_apply Plane R R']
  · simp [formsIn, Chart.connection, H.dbar_algebraMap, ← IsScalarTower.algebraMap_apply Plane R R']

end SourceRestriction

section Example

/-- The algebra `A₀ = ℚ[x, y][z̄]`. -/
abbrev Coeff : Type := Polynomial Plane

/-- The algebra `A₀` with the derivations `∂/∂z̄` and `∂/∂x`. -/
noncomputable def globalChart : Chart Coeff where
  dbar := (Polynomial.derivative' (R := Plane)).restrictScalars ℚ
  dx := PolynomialModule.equivPolynomialSelf.compDer
    (MvPolynomial.pderiv 0 : Derivation ℚ Plane Plane).mapCoeffs
  dbar_algebraMap g := Polynomial.derivative_C
  dx_algebraMap g := by
    ext n : 2
    change MvPolynomial.pderiv 0 ((Polynomial.C g).coeff n) = (Polynomial.C _).coeff n
    rw [Polynomial.coeff_C, Polynomial.coeff_C]
    split <;> simp
  dx_dbar a := by
    ext n : 2
    change MvPolynomial.pderiv 0 ((Polynomial.derivative a).coeff n) =
      (Polynomial.derivative (PolynomialModule.equivPolynomialSelf
        ((MvPolynomial.pderiv 0 : Derivation ℚ Plane Plane).mapCoeffs a))).coeff n
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]
    change _ = MvPolynomial.pderiv 0 (a.coeff (n + 1)) * _
    simp [mul_comm]

/-- The functions `A₀[1/f]` on the open set `U = {f ≠ 0}`, with the same derivations. -/
noncomputable def localChart (f : Coeff) : Chart (Localization.Away f) where
  dbar := localizedDerivation f globalChart.dbar
  dx := localizedDerivation f globalChart.dx
  dbar_algebraMap g := by
    rw [IsScalarTower.algebraMap_apply Plane Coeff (Localization.Away f),
      localizedDerivation_algebraMap, globalChart.dbar_algebraMap, map_zero]
  dx_algebraMap g := by
    rw [IsScalarTower.algebraMap_apply Plane Coeff (Localization.Away f),
      localizedDerivation_algebraMap, globalChart.dx_algebraMap,
      ← IsScalarTower.algebraMap_apply Plane Coeff (Localization.Away f)]
  dx_dbar := localizedDerivation_comm f globalChart.dx_dbar

/-- The restriction to the open set. -/
theorem isRestriction (f : Coeff) : IsRestriction globalChart (localChart f) where
  dbar_algebraMap := localizedDerivation_algebraMap f globalChart.dbar
  dx_algebraMap := localizedDerivation_algebraMap f globalChart.dx

end Example

section Theorem

variable (f : Coeff)

/-- If `∂z/∂z̄ = 1` for an element `z`, then the algebra of forms has a nonzero element of degree
one, namely `ε`, and `d z = ε`, so that its differential is not zero. -/
theorem Chart.forms_nontrivial {R : Type} [CommRing R] [Algebra ℚ R] [Algebra Plane R]
    [Nontrivial R] (C : Chart R) {z : R} (hz : C.dbar z = 1) :
    (ε : R[ε]) ∈ C.forms.gr 1 ∧ (ε : R[ε]) ≠ 0 ∧ C.forms.d (inl z) = ε := by
  refine ⟨mem_dolbeaultGr.2 ⟨.inr rfl, .inl rfl⟩, fun h ↦ ?_, ?_⟩
  · simpa using congrArg TrivSqZeroExt.snd h
  · rw [dolbeaultCdga_d, fst_inl, hz]
    rfl

theorem dbar_X : globalChart.dbar Polynomial.X = 1 := Polynomial.derivative_X

theorem dbar_localX : (localChart f).dbar (algebraMap Coeff _ Polynomial.X) = 1 := by
  rw [(isRestriction f).dbar_algebraMap, dbar_X, map_one]

variable {f} in
/-- The restriction to `U` is injective on functions. -/
theorem algebraMap_injective (hf : f ≠ 0) :
    Function.Injective (algebraMap Coeff (Localization.Away f)) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hf)

/-- If `c` is not zero, then the differential of the global model is not zero on the generator
`e₁ = (0, 1, 0)`, although the Koszul differential of `e₁` is zero. So the global model is not the
extension of the complex over `O` with its generators. -/
theorem source_d_generator_ne_zero {c : Coeff} (hc : c ≠ 0) :
    (globalChart.source c).d (FormsIn.incl (R := Coeff) (0, 1, 0)) ≠ 0 := by
  intro h
  have h' := congrArg (fun u : FormsIn (Coeff × Coeff × Coeff) ↦ u.2.2.2) h
  simp [formsIn, Chart.connection, hc] at h'

/-- For `f = z̄` the image of `O` consists of all functions on `U` which do not depend on `z̄`. So
`O` is the algebra of all holomorphic functions on `U` in this model. -/
theorem exists_of_dbar_eq_zero (s : Localization.Away (Polynomial.X : Coeff))
    (hs : (localChart Polynomial.X).dbar s = 0) :
    ∃ g : Plane, algebraMap Plane (Localization.Away (Polynomial.X : Coeff)) g = s := by
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (Polynomial.X : Coeff) s
  have hX (m : ℕ) : (Polynomial.X : Coeff) * globalChart.dbar (Polynomial.X ^ m) =
      (m : Coeff) * Polynomial.X ^ m := by
    rw [Derivation.leibniz_pow, dbar_X]
    cases m with
    | zero => simp
    | succ m => simp [pow_succ]; ring
  have h₁ : (Polynomial.X : Coeff) * Polynomial.derivative p = n * p := by
    refine algebraMap_injective Polynomial.X_ne_zero ?_
    have h := congr_arg (localChart Polynomial.X).dbar hp
    rw [Derivation.leibniz, hs, smul_zero, add_zero, ← map_pow,
      (isRestriction _).dbar_algebraMap, (isRestriction _).dbar_algebraMap, smul_eq_mul] at h
    change _ = algebraMap _ _ (Polynomial.derivative p) at h
    rw [map_mul, ← h, mul_left_comm, ← map_mul, hX, map_mul, map_mul, ← hp, map_pow]
    ring
  have h₂ : p = Polynomial.C (p.coeff n) * Polynomial.X ^ n := by
    ext m : 2
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hm
    · rw [hm]
    · have h := congr_arg (fun q : Coeff ↦ q.coeff m) h₁
      have hm' : ((Polynomial.X : Coeff) * Polynomial.derivative p).coeff m = m * p.coeff m := by
        cases m with
        | zero => simp
        | succ m => simp [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, mul_comm]
      have hc : ((n : Coeff) * p).coeff m = n * p.coeff m := by
        rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul]
      simp only [hm', hc] at h
      have h' : ((m : Plane) - n) * p.coeff m = 0 := by rw [sub_mul, h, sub_self]
      exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 (Nat.cast_injective.ne hm))
  refine ⟨p.coeff n, ?_⟩
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (Polynomial.X : Coeff))
    (Polynomial.X : Coeff)).pow n
  refine hu.mul_right_cancel ?_
  rw [hp, IsScalarTower.algebraMap_apply Plane Coeff (Localization.Away _), ← map_pow, ← map_mul]
  exact congr_arg _ h₂.symm

/-- If `f` is not a unit, then the restriction to `U` is not an isomorphism, since `1/f` is not the
restriction of a form. -/
theorem not_surjective_restriction (hf : f ≠ 0) (hf' : ¬ IsUnit f) :
    ¬ Function.Surjective (isRestriction f).hom.toAlgHom := by
  intro h
  have hinj := algebraMap_injective hf
  obtain ⟨a, ha⟩ := h (inl (IsLocalization.Away.invSelf f))
  have ha' := congr_arg TrivSqZeroExt.fst ha
  rw [IsRestriction.hom_apply, fst_restrictHom, fst_inl] at ha'
  refine hf' (IsUnit.of_mul_eq_one a.fst (hinj ?_))
  rw [map_mul, ha', IsLocalization.Away.mul_invSelf, map_one]

/-- The restriction of the foliation to `U` is singular as well: if `f` is a unit for some constant
value `g` of `z̄`, then the module `A₀[1/f] ⊗ F` is not projective. For example, this holds for
`f = z̄` with `g = 1`. -/
theorem not_projective_restriction (g : Plane) (hg : IsUnit (f.eval g)) :
    ¬ Module.Projective (Localization.Away f) (Localization.Away f ⊗[Plane] Fol) := by
  intro _
  let ev : Localization.Away f →+* Plane :=
    IsLocalization.Away.lift f (g := Polynomial.evalRingHom g) hg
  let _ := ev.toAlgebra
  have : IsScalarTower Plane (Localization.Away f) Plane := .of_algebraMap_eq fun r ↦ by
    change r = ev _
    rw [IsScalarTower.algebraMap_apply Plane Coeff (Localization.Away f)]
    exact ((IsLocalization.Away.lift_eq f hg _).trans (Polynomial.eval_C)).symm
  exact not_projective_xyIdeal (k := ℚ) (.of_equiv
    (AlgebraTensorModule.cancelBaseChange Plane (Localization.Away f) Plane Plane Fol ≪≫ₗ
      TensorProduct.lid Plane Fol))

/-- **The example is not trivial.** Let `U` be the open set `z̄ ≠ 0`. The differentials of both
algebras of forms map `z̄` to the nonzero form `ε` of degree one. The restriction to `U` is not
surjective. The modules `F` and `A₀[1/z̄] ⊗ F` are not projective, that is, the foliation is
singular, also on `U`. -/
theorem example_nontrivial :
    ((ε : Coeff[ε]) ∈ globalChart.forms.gr 1 ∧ (ε : Coeff[ε]) ≠ 0 ∧
      globalChart.forms.d (inl Polynomial.X) = ε) ∧
    ((ε : (Localization.Away (Polynomial.X : Coeff))[ε]) ∈ (localChart Polynomial.X).forms.gr 1 ∧
      (ε : (Localization.Away (Polynomial.X : Coeff))[ε]) ≠ 0 ∧
      (localChart Polynomial.X).forms.d (inl (algebraMap Coeff _ Polynomial.X)) = ε) ∧
    ¬ Function.Surjective (isRestriction Polynomial.X).hom.toAlgHom ∧
    ¬ Module.Projective Plane Fol ∧
    ¬ Module.Projective (Localization.Away (Polynomial.X : Coeff))
      (Localization.Away (Polynomial.X : Coeff) ⊗[Plane] Fol) := by
  have : Nontrivial (Localization.Away (Polynomial.X : Coeff)) :=
    (algebraMap_injective Polynomial.X_ne_zero).nontrivial
  exact ⟨globalChart.forms_nontrivial dbar_X, (localChart _).forms_nontrivial (dbar_localX _),
    not_surjective_restriction _ Polynomial.X_ne_zero Polynomial.not_isUnit_X,
    not_projective_xyIdeal, not_projective_restriction _ 1 (by simp)⟩

/-- **The comparison theorem for the example.** Let `f` and `c` be elements of `A₀ = ℚ[x, y, z̄]`
and let `b` be an element of `O = ℚ[x, y]`. There are

* the `L∞`-algebroids `ℓF`, `ℓ` and `ℓ'` of the vector fields `(x, y) ∂ₓ` over `O`, over the forms
  and over the forms on `U = {f ≠ 0}`;
* the `L∞`-algebroid `m` of the explicit model on the Koszul complex over `O`, for the parameter
  `b`;
* an `L∞`-algebroid `s` on the Koszul complex with coefficients in the forms, whose differential
  contains the connection for `c`, for which the resolution is a strict morphism to `ℓ`,

and for these data all conclusions of `HolFol.isContractibleKan_local_comparisons` hold. There are
no further hypotheses. -/
theorem exists_local_comparison (c : Coeff) (b : Plane) :
    ∃ (ℓF : LInfAlgebroid (DGModule.ofModule ℚ Plane Fol).shift.toGrModule)
      (m : LInfAlgebroid (xyComplex ℚ).shift.toGrModule)
      (ℓ : LInfAlgebroid globalChart.target.shift.toGrModule)
      (s : LInfAlgebroid (globalChart.source c).shift.toGrModule)
      (ℓ' : LInfAlgebroid (localChart f).target.shift.toGrModule),
      (xyAlgebroid ℚ).IsShift ℓF ∧ (xyModel b).IsShift m ∧ globalChart.vectorFields.IsShift ℓ ∧
      (localChart f).vectorFields.IsShift ℓ' ∧
      (∀ x, s.q (ι _ x) = (globalChart.source c).shift.d x) ∧
      IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid
        (shiftHom _ (globalChart.resolution c).p) ∧
      ∃ (R' : AdaptedResolution (Localization.Away f)
          (Localization.Away f ⊗[Coeff] (Coeff × Coeff × Coeff))
          (Localization.Away f ⊗[Coeff] (Coeff ⊗[Plane] Fol)) 0
          ((localChart f).source (algebraMap Coeff _ c)) (localChart f).target)
        (S' : AdaptedResolution (Localization.Away f) (Localization.Away f ⊗[Plane] XYModule ℚ)
          (Localization.Away f ⊗[Plane] Fol) 0
          ((xyComplex ℚ).dolbeault (localChart f).isClosedBase) (localChart f).target)
        (s' : LInfAlgebroid ((localChart f).source (algebraMap Coeff _ c)).shift.toGrModule)
        (m' : LInfAlgebroid
          ((xyComplex ℚ).dolbeault (localChart f).isClosedBase).shift.toGrModule)
        (hs' : ∀ x, s'.q (ι _ x) = ((localChart f).source (algebraMap Coeff _ c)).shift.d x)
        (hm₁ : ∀ x, m'.q (ι _ x) =
          ((xyComplex ℚ).dolbeault (localChart f).isClosedBase).shift.d x),
        IsStrictHom s'.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid (shiftHom _ R'.p) ∧
        IsStrictHom m'.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid (shiftHom _ S'.p) ∧
        (∀ x, R'.p (restrictSource _ _ x) =
          restrictTarget _ _ ((globalChart.resolution c).p x)) ∧
        (∀ a x, S'.p (a ⊗ₜ x) = a ⊗ₜ (xyResolution ℚ).p x) ∧
        IsStrictHomOver (isRestriction f).hom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid
          (shiftLin _ _ (restrictSource _ _)) ∧
        IsStrictHomOver (localChart f).isClosedBase.hom m.toPreLInfAlgebroid m'.toPreLInfAlgebroid
          (shiftLin _ _ (dolbeaultInc ℚ _ (XYModule ℚ))) ∧
        IsContractibleKan (homSSet hm₁ hs' (localChart f).target.shift (shiftHom _ S'.p)
          (shiftHom _ R'.p)) ∧
        (∃ G : LInfHom m'.toPreLInfAlgebroid s'.toPreLInfAlgebroid,
          ∀ w, shiftHom _ R'.p (G.F w) = shiftHom _ S'.p (letter _ w)) ∧
        ∀ G : LInfHom m'.toPreLInfAlgebroid s'.toPreLInfAlgebroid,
          (∀ w, shiftHom _ R'.p (G.F w) = shiftHom _ S'.p (letter _ w)) →
            IsQuasiIso ((xyComplex ℚ).dolbeault (localChart f).isClosedBase).shift
              ((localChart f).source (algebraMap Coeff _ c)).shift (G.F ∘ₗ ι _) := by
  obtain ⟨ℓF, hℓF⟩ := (xyAlgebroid ℚ).exists_isShift
  obtain ⟨m, hm⟩ := (xyModel b).exists_isShift
  obtain ⟨ℓ, hℓ⟩ := globalChart.vectorFields.exists_isShift
  obtain ⟨ℓ', hℓ'⟩ := (localChart f).vectorFields.exists_isShift
  obtain ⟨s, hs, -, -, hp⟩ := exists_adapted_transfer_strict
    (isFormAlgebra_dolbeaultCdga globalChart.dbar) hℓ (globalChart.resolution c)
  have H := isRestriction f
  exact ⟨ℓF, m, ℓ, s, ℓ', hℓF, hm, hℓ, hℓ', hs, hp,
    isContractibleKan_local_comparisons (isFormAlgebra_dolbeaultCdga (localChart f).dbar)
      (localChart f).isClosedBase (localChart f).action hℓF hℓ' (xyResolution ℚ)
      (xyResolution ℚ).exact_lTensor hm.q_eq_d (xyModel_isStrictHom hm hℓF)
      (globalChart.resolution c) hℓ hs hp H.hom_algebraMap (globalChart.resolution c).exact_lTensor
      H.isBaseChange_target H.restrictTarget_d H.restrictTarget_bracket H.restrictTarget_anchor
      (H.isBaseChange_source c) (H.restrictSource_d c)⟩

end Theorem

end LocalExample

#print axioms LocalExample.example_nontrivial
#print axioms LocalExample.exists_local_comparison
