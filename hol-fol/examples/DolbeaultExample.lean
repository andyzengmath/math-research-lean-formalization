import HolFol
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.LinearCombination

/-!
# An example with forms of positive degree

In the example of the library the algebra `𝓐` is concentrated in degree zero. Here the algebra of
forms has a nonzero part of degree one and a nonzero differential, and the differential of the
resolution has a nonzero part of form degree one. So the filtration by form degree has two steps,
the flatness of `𝓐` over `A₀` is not the trivial case `𝓐 = A₀`, and there are elements of `𝓐` of odd
degree, for which the signs matter.

This is a polynomial model of a Dolbeault complex in one antiholomorphic variable. It is not the
Dolbeault complex itself: the coefficients are polynomials over `ℚ` and not smooth functions. The
forms of degree one are the multiples `a ε`, where `ε` plays the role of `dz̄`.

## The data

* `A₀ = ℚ[x, y, z̄]` and `𝓐 = A₀ ⊕ A₀ ε` with `|ε| = 1`, `ε² = 0` and `d a = (∂a/∂z̄) ε`. The
  underlying algebra is the algebra of dual numbers `A₀[ε]`.
* The target is the ideal `(x, y)` with coefficients in `𝓐`. The element `f` stands for the vector
  field `f ∂ₓ`.
* The resolution is the Koszul complex `A₀ → A₀²` with coefficients in `𝓐`. Its total differential
  is `d₀ + ε ∇`, where `d₀` is the Koszul differential and `∇` is a connection along `∂/∂z̄` which
  depends on a parameter `c ∈ A₀`. For `c = 0` it is the derivative of the coefficients. For `c ≠ 0`
  it is not zero on the generator `(0, 1, 0)` of the complex.

The first two sections extend a dg module, an adapted resolution and a Lie algebroid over a
commutative algebra `R` to `R[ε]`. The last section applies this to the constructions of
`HolFol.Example` over `A₀`.

## What is tested

* `isFormAlgebra_dolbeaultCdga`, `dolbeaultCdga_nontrivial`: the hypotheses on the algebra hold, `ε`
  is a nonzero element of degree one, and `d z̄ = ε`.
* `koszulForms_d_incV`, `koszulForms_formPart_ne_zero`, `koszulForms_formPart_generator_ne_zero`:
  the part of form degree one of the differential of the resolution, and explicit elements on which
  it is not zero.
* `idealForms_nontrivial`: the target is not concentrated in degree zero.
* `adapted_transfer_and_independence`: the theorems `HolFol.exists_adapted_transfer_strict`,
  `HolFol.isContractibleKan_adapted_structures`, `HolFol.isContractibleKan_adapted_comparisons` and
  `HolFol.exists_adapted_comparison` for these data. The comparisons are between the resolutions for
  two parameters `c` and `c'`, which may be different.
-/

namespace DolbeaultExample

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

variable {k R N N' : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- The module `R[ε] ⊗ N` of forms with values in `N`. The pair `(m, n)` stands for `m + ε n`. -/
def FormsIn (N : Type*) : Type _ := N × N

namespace FormsIn

/-- The element `m + ε n`. -/
def mk (m n : N) : FormsIn N := (m, n)

@[simp] theorem fst_mk (m n : N) : (mk m n).1 = m := rfl

@[simp] theorem snd_mk (m n : N) : (mk m n).2 = n := rfl

@[ext]
theorem ext {u v : FormsIn N} (h₁ : u.1 = v.1) (h₂ : u.2 = v.2) : u = v := Prod.ext h₁ h₂

variable [AddCommGroup N] [Module k N] [Module R N] [AddCommGroup N'] [Module k N'] [Module R N']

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

/-- If `N` is the extension of scalars of `V` for `𝓐 = R`, then `FormsIn N` is the extension of
scalars of `V` for `𝓐 = R[ε]`. -/
theorem bijective_extMap_comp {V : Type*} [AddCommGroup V] [Module R V] {f : V →ₗ[R] N}
    (hf : Function.Bijective (extMap (A := R) f)) :
    Function.Bijective (extMap (A := R[ε]) (incl ∘ₗ f)) := by
  have hf' : Function.Bijective f := by
    have h : f = extMap (A := R) f ∘ₗ (TensorProduct.lid R V).symm.toLinearMap := by ext; simp
    rw [h]
    exact hf.comp (TensorProduct.lid R V).symm.bijective
  have h : extMap (A := R[ε]) (incl ∘ₗ f) = extMap (A := R[ε]) incl ∘ₗ
      ((LinearEquiv.ofBijective f hf').lTensor R[ε]).toLinearMap :=
    TensorProduct.ext' fun _ _ ↦ rfl
  rw [h]
  exact bijective_extMap_incl.comp (LinearEquiv.bijective _)

/-- The extension of a linear map to the forms. -/
def map (f : N →ₗ[R] N') : FormsIn N →ₗ[R[ε]] FormsIn N' where
  toFun u := mk (f u.1) (f u.2)
  map_add' u v := by ext <;> simp
  map_smul' a u := by ext <;> simp

@[simp] theorem fst_map (f : N →ₗ[R] N') (u : FormsIn N) : (map f u).1 = f u.1 := rfl

@[simp] theorem snd_map (f : N →ₗ[R] N') (u : FormsIn N) : (map f u).2 = f u.2 := rfl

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

variable [AddCommGroup N] [Module k N] [Module R N] [AddCommGroup N'] [Module k N'] [Module R N']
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

theorem mem_gr_ofModule {i : ℤ} {u : FormsIn N} :
    u ∈ FormsIn.gr (DGModule.ofModule k R N).gr i ↔ (i = 0 ∨ u.1 = 0) ∧ (i = 1 ∨ u.2 = 0) :=
  and_congr mem_concGr (mem_concGr.trans (by rw [sub_eq_zero]))

/-- A homogeneous form with values in a module in degree zero is of the form `m` or `ε n`. -/
theorem gr_ofModule_cases {i : ℤ} {u : FormsIn N}
    (hu : u ∈ FormsIn.gr (DGModule.ofModule k R N).gr i) :
    (i = 0 ∧ ∃ m, u = .mk m 0) ∨ (i = 1 ∧ ∃ n, u = .mk 0 n) ∨ u = 0 := by
  obtain ⟨rfl | h₀, h₁⟩ := mem_gr_ofModule.1 hu
  · exact .inl ⟨rfl, u.1, FormsIn.ext rfl (by simpa using h₁)⟩
  · rcases h₁ with rfl | h₁
    · exact .inr (.inl ⟨rfl, u.2, FormsIn.ext h₀ rfl⟩)
    · exact .inr (.inr (FormsIn.ext h₀ h₁))

/-- **The extension of an adapted resolution to the forms.** Let `S` be an adapted resolution over
the algebra `R` in degree zero, with connections on both sides which are compatible with the map of
the resolution. The forms with values in `S`, with the total differentials, are an adapted
resolution over `R[ε]`. -/
noncomputable def formsResolution {V L₀ : Type*} [AddCommGroup V] [Module R V] [AddCommGroup L₀]
    [Module R L₀] {t : ℤ} {𝓝 : DGModule (Cdga.ofComm k R) N} {𝓝' : DGModule (Cdga.ofComm k R) N'}
    (S : AdaptedResolution R V L₀ t 𝓝 𝓝') (C : Connection δ 𝓝) (C' : Connection δ 𝓝')
    (h : ∀ n, S.p (C.op n) = C'.op (S.p n)) :
    AdaptedResolution R V L₀ t (formsIn 𝓝 C) (formsIn 𝓝' C') where
  r := S.r
  gr := S.gr
  gr_eq_bot := S.gr_eq_bot
  projective := S.projective
  incV := FormsIn.incl ∘ₗ S.incV
  incV_mem hv := FormsIn.mem_gr.2 ⟨S.incV_mem hv, zero_mem _⟩
  bijective_incV := FormsIn.bijective_extMap_comp S.bijective_incV
  incL := FormsIn.incl ∘ₗ S.incL
  incL_mem l := FormsIn.mem_gr.2 ⟨S.incL_mem l, zero_mem _⟩
  bijective_incL := FormsIn.bijective_extMap_comp S.bijective_incL
  d₀ := S.d₀
  d₀_mem := S.d₀_mem
  d_incV v := by
    have h₀ : 𝓝.d (S.incV v) = S.incV (S.d₀ v) := by
      have H := S.d_incV v
      rw [Submodule.span_eq_bot.2] at H
      · exact sub_eq_zero.1 H
      · rintro _ ⟨i, hi, a, ha, x, rfl⟩
        rw [(Cdga.mem_ofComm_gr.1 ha).resolve_left hi.ne', zero_smul]
    refine Submodule.subset_span ⟨1, one_pos, ε, mem_dolbeaultGr.2 ⟨.inr rfl, .inl rfl⟩,
      FormsIn.incl (R := R) (C.op (S.incV v)), ?_⟩
    ext <;> simp [formsIn, h₀]
  p₀ := S.p₀
  p₀_eq_zero := S.p₀_eq_zero
  p₀_surjective := S.p₀_surjective
  p₀_d₀ := S.p₀_d₀
  exact_p₀ := S.exact_p₀
  d₀_d₀ := S.d₀_d₀
  exact_d₀ := S.exact_d₀
  p := FormsIn.map (S.p.restrictScalars R)
  p_incV v := by ext <;> simp [S.p_incV]
  p_d u := by ext <;> simp [formsIn, S.p_d, h]

/-- **The extension of a Lie algebroid to the forms.** Let `Λ` be a Lie algebroid over `R` in degree
zero, with a connection which is compatible with the bracket and the anchor. The extended bracket is
`[m + ε n, m' + ε n'] = [m, m'] + ε ([m, n'] + [n, m'])`, and the anchor is extended in the same
way. -/
noncomputable def formsAlgebroid (Λ : DGLieAlgebroid (DGModule.ofModule k R N))
    (C : Connection δ (DGModule.ofModule k R N))
    (hbracket : ∀ x y, C.op (Λ.bracket x y) = Λ.bracket (C.op x) y + Λ.bracket x (C.op y))
    (hanchor : ∀ x a, δ (Λ.anchor x a) = Λ.anchor (C.op x) a + Λ.anchor x (δ a)) :
    DGLieAlgebroid (formsIn (DGModule.ofModule k R N) C) where
  bracket := LinearMap.mk₂ k
    (fun u v ↦ .mk (Λ.bracket u.1 v.1) (Λ.bracket u.1 v.2 + Λ.bracket u.2 v.1))
    (fun u u' v ↦ by ext <;> simp [add_add_add_comm]) (fun r u v ↦ by ext <;> simp)
    (fun u v v' ↦ by ext <;> simp [add_add_add_comm]) (fun r u v ↦ by ext <;> simp)
  anchor := LinearMap.mk₂ k
    (fun u a ↦ inl (Λ.anchor u.1 a.fst) + inr (Λ.anchor u.1 a.snd + Λ.anchor u.2 a.fst))
    (fun u u' a ↦ by ext <;> simp [add_add_add_comm]) (fun r u a ↦ by ext <;> simp)
    (fun u a a' ↦ by ext <;> simp [add_add_add_comm]) (fun r u a ↦ by ext <;> simp)
  bracket_mem {i j u v} hu hv := by
    rcases gr_ofModule_cases hu with ⟨rfl, x, rfl⟩ | ⟨rfl, x, rfl⟩ | rfl <;>
    rcases gr_ofModule_cases hv with ⟨rfl, y, rfl⟩ | ⟨rfl, y, rfl⟩ | rfl <;>
    refine mem_gr_ofModule.2 ?_ <;> simp
  anchor_mem {i j u a} hu ha := by
    rcases gr_ofModule_cases hu with ⟨rfl, x, rfl⟩ | ⟨rfl, x, rfl⟩ | rfl <;>
    rcases dolbeaultGr_cases ha with ⟨rfl, r, rfl⟩ | ⟨rfl, r, rfl⟩ | rfl <;>
    refine mem_dolbeaultGr.2 ?_ <;> simp
  bracket_skew {i j u v} hu hv := by
    have h (x y : N) : Λ.bracket x y = -Λ.bracket y x := by
      simpa using Λ.bracket_skew (mem_ofModule x) (mem_ofModule y)
    rcases gr_ofModule_cases hu with ⟨rfl, x, rfl⟩ | ⟨rfl, x, rfl⟩ | rfl <;>
    rcases gr_ofModule_cases hv with ⟨rfl, y, rfl⟩ | ⟨rfl, y, rfl⟩ | rfl <;>
    ext <;> simp [← h]
  jacobi {i j u v} hu hv w := by
    have h (x y z : N) : Λ.bracket x (Λ.bracket y z) =
        Λ.bracket (Λ.bracket x y) z + Λ.bracket y (Λ.bracket x z) := by
      simpa using Λ.jacobi (mem_ofModule x) (mem_ofModule y) z
    rcases gr_ofModule_cases hu with ⟨rfl, x, rfl⟩ | ⟨rfl, x, rfl⟩ | rfl <;>
    rcases gr_ofModule_cases hv with ⟨rfl, y, rfl⟩ | ⟨rfl, y, rfl⟩ | rfl <;>
    ext <;> simp [← h]
  d_bracket {i u} hu v := by
    rcases gr_ofModule_cases hu with ⟨rfl, x, rfl⟩ | ⟨rfl, x, rfl⟩ | rfl <;>
    ext <;> simp [formsIn, hbracket]
  anchor_mul {i j u a} hu ha b := by
    have h (x : N) (a b : R) : Λ.anchor x (a * b) = Λ.anchor x a * b + a * Λ.anchor x b := by
      simpa using Λ.anchor_mul (mem_ofModule x) (Cdga.mem_ofComm_gr.2 (.inl rfl)) b
    rcases gr_ofModule_cases hu with ⟨rfl, x, rfl⟩ | ⟨rfl, x, rfl⟩ | rfl <;>
    rcases dolbeaultGr_cases ha with ⟨rfl, r, rfl⟩ | ⟨rfl, r, rfl⟩ | rfl <;>
    ext <;> simp [h]
  anchor_smul a u b := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [Λ.anchor_smul]
    · simp [Λ.anchor_smul]
      ring
  anchor_bracket {i j u v} hu hv a := by
    have h (x y : N) (a : R) : Λ.anchor (Λ.bracket x y) a =
        Λ.anchor x (Λ.anchor y a) - Λ.anchor y (Λ.anchor x a) := by
      simpa using Λ.anchor_bracket (mem_ofModule x) (mem_ofModule y) a
    rcases gr_ofModule_cases hu with ⟨rfl, x, rfl⟩ | ⟨rfl, x, rfl⟩ | rfl <;>
    rcases gr_ofModule_cases hv with ⟨rfl, y, rfl⟩ | ⟨rfl, y, rfl⟩ | rfl <;>
    ext <;> simp [h]
  anchor_d {i u} hu a := by
    rcases gr_ofModule_cases hu with ⟨rfl, x, rfl⟩ | ⟨rfl, x, rfl⟩ | rfl <;>
    ext <;> simp [formsIn, dolbeaultCdga_d, hanchor]
  leibniz {i j u a} hu ha v := by
    have h (x : N) (a : R) (y : N) :
        Λ.bracket x (a • y) = Λ.anchor x a • y + a • Λ.bracket x y := by
      simpa using Λ.leibniz (mem_ofModule x) (Cdga.mem_ofComm_gr.2 (.inl rfl)) y
    rcases gr_ofModule_cases hu with ⟨rfl, x, rfl⟩ | ⟨rfl, x, rfl⟩ | rfl <;>
    rcases dolbeaultGr_cases ha with ⟨rfl, r, rfl⟩ | ⟨rfl, r, rfl⟩ | rfl <;>
    ext <;> simp [h, -map_smul]

end Modules

section Example

open MvPolynomial

/-- The algebra `A₀ = ℚ[x, y, z̄]`, with `x = X 0`, `y = X 1` and `z̄ = X 2`. -/
abbrev Coeff : Type := MvPolynomial (Fin 3) ℚ

/-- The derivation `∂/∂z̄` of `A₀`. -/
noncomputable abbrev dbar : Derivation ℚ Coeff Coeff := pderiv 2

/-- The ideal `(x, y)` of `A₀`. An element `f` stands for the vector field `f ∂ₓ`. -/
noncomputable def axisIdeal : Ideal Coeff := Ideal.span {X 0, X 1}

theorem mem_axisIdeal {f : Coeff} : f ∈ axisIdeal ↔ ∃ a b, a * X 0 + b * X 1 = f :=
  Ideal.mem_span_pair

/-- The Koszul differential `h ↦ (-y h, x h)`. -/
noncomputable def koszul : Coeff →ₗ[Coeff] Coeff × Coeff :=
  LinearMap.toSpanSingleton Coeff (Coeff × Coeff) (-X 1, X 0)

@[simp]
theorem koszul_apply (h : Coeff) : koszul h = (-(X 1 * h), X 0 * h) := by
  simp [koszul, mul_comm]

/-- The augmentation `(a, b) ↦ a x + b y`. -/
noncomputable def augmentation : Coeff × Coeff →ₗ[Coeff] axisIdeal :=
  ((LinearMap.toSpanSingleton Coeff Coeff (X 0)).coprod
    (LinearMap.toSpanSingleton Coeff Coeff (X 1))).codRestrict axisIdeal
      fun u ↦ mem_axisIdeal.2 ⟨u.1, u.2, rfl⟩

@[simp]
theorem coe_augmentation (u : Coeff × Coeff) :
    (augmentation u : Coeff) = u.1 * X 0 + u.2 * X 1 := rfl

theorem koszul_injective : Function.Injective koszul := fun a b h ↦ by
  simpa using congrArg Prod.snd h

theorem exact_koszul_augmentation : Function.Exact koszul augmentation := fun u ↦ by
  constructor
  · intro h
    have h' : u.1 * X 0 + u.2 * X 1 = 0 := congrArg Subtype.val h
    have h₁ : X 0 ∣ u.2 * X 1 := ⟨-u.1, by linear_combination h'⟩
    obtain ⟨c, hc⟩ : X 0 ∣ u.2 := (prime_X.dvd_or_dvd h₁).resolve_right (by simp [X_dvd_X])
    refine ⟨c, (koszul_apply c).trans (Prod.ext ?_ hc.symm)⟩
    refine mul_right_cancel₀ (X_ne_zero (R := ℚ) (0 : Fin 3)) ?_
    linear_combination -h' + X 1 * hc
  · rintro ⟨h, rfl⟩
    refine Subtype.ext ?_
    simp only [koszul_apply, coe_augmentation, ZeroMemClass.coe_zero]
    ring

theorem augmentation_surjective : Function.Surjective augmentation := fun ⟨f, hf⟩ ↦ by
  obtain ⟨a, b, h⟩ := mem_axisIdeal.1 hf
  exact ⟨(a, b), Subtype.ext h⟩

theorem dbar_mem_axisIdeal {f : Coeff} (hf : f ∈ axisIdeal) : dbar f ∈ axisIdeal := by
  obtain ⟨a, b, rfl⟩ := mem_axisIdeal.1 hf
  exact mem_axisIdeal.2 ⟨dbar a, dbar b, by simp [mul_comm]⟩

/-- The operator `∂/∂z̄` on the ideal `(x, y)`. -/
noncomputable def idealConnection : Connection dbar (DGModule.ofModule ℚ Coeff axisIdeal) where
  op :=
    { toFun f := ⟨dbar f, dbar_mem_axisIdeal f.property⟩
      map_add' f g := by ext; simp
      map_smul' r f := by ext; simp }
  op_mem {i f} hf := mem_concGr.2 ((mem_concGr.1 hf).imp_right fun h ↦ by simp [h])
  op_smul r f := Subtype.ext (by simp [mul_comm, add_comm])
  op_d f := by simp

/-- The connection `(h, a, b) ↦ (∂h - c y h, ∂a - c y a, ∂b + c x a)` on the Koszul complex, where
`∂ = ∂/∂z̄`. It is the sum of `∂` and `d₀ σ + σ d₀`, where `d₀` is the Koszul differential and
`σ (h, a, b) = (c a, 0, 0)`. Therefore it commutes with `d₀`. -/
noncomputable def koszulConnection (c : Coeff) : Connection dbar (DGModule.twoTerm ℚ koszul) where
  op :=
    { toFun u := (dbar u.1 - c * X 1 * u.1, dbar u.2.1 - c * X 1 * u.2.1,
        dbar u.2.2 + c * X 0 * u.2.1)
      map_add' u v := by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
      map_smul' r u := by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [smul_sub] }
  op_mem {i u} hu := by
    obtain ⟨h₁, h₂⟩ := mem_twoTermGr.1 hu
    exact mem_twoTermGr.2 ⟨h₁.imp_right fun h ↦ by simp [h], h₂.imp_right fun h ↦ by simp [h]⟩
  op_smul r u := by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  op_d u := by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- The forms with values in the ideal `(x, y)`. -/
noncomputable abbrev idealForms : DGModule (dolbeaultCdga dbar) (FormsIn axisIdeal) :=
  formsIn _ idealConnection

/-- The forms with values in the Koszul complex, with the total differential given by `c`. -/
noncomputable abbrev koszulForms (c : Coeff) :
    DGModule (dolbeaultCdga dbar) (FormsIn (Coeff × Coeff × Coeff)) :=
  formsIn _ (koszulConnection c)

/-- The map of the Koszul resolution over `A₀` is the augmentation. -/
@[simp]
theorem ofExact_p (u : Coeff × Coeff × Coeff) :
    (AdaptedResolution.ofExact ℚ koszul augmentation koszul_injective exact_koszul_augmentation
      augmentation_surjective).p u = augmentation u.2 := rfl

/-- The Koszul resolution of the forms with values in `(x, y)`. -/
noncomputable def koszulResolution (c : Coeff) :
    AdaptedResolution Coeff (Coeff × Coeff × Coeff) axisIdeal 0 (koszulForms c) idealForms :=
  formsResolution (.ofExact ℚ koszul augmentation koszul_injective exact_koszul_augmentation
    augmentation_surjective) (koszulConnection c) idealConnection fun u ↦ Subtype.ext (by
      simp [koszulConnection, idealConnection]
      ring)

theorem koszulResolution_incV (c : Coeff) (v : Coeff × Coeff × Coeff) :
    (koszulResolution c).incV v = .mk v 0 := rfl

theorem koszulResolution_d₀ (c : Coeff) (v : Coeff × Coeff × Coeff) :
    (koszulResolution c).d₀ v = (0, koszul v.1) := rfl

/-- The dg Lie algebroid of the vector fields `f ∂ₓ`, where `f` is a form with values in
`(x, y)`. -/
noncomputable def vectorFields : DGLieAlgebroid idealForms :=
  formsAlgebroid (.ofDerivation (pderiv 0) axisIdeal) idealConnection
    (fun f g ↦ Subtype.ext (by
      simp [idealConnection, DGLieAlgebroid.coe_ofDerivation_bracket, pderiv_comm (2 : Fin 3) 0]
      ring))
    (fun f a ↦ by
      simp [idealConnection, DGLieAlgebroid.ofDerivation_anchor, pderiv_comm (2 : Fin 3) 0]
      ring)

/-- The algebra of forms has a nonzero element of degree one, namely `ε`, and `d z̄ = ε`, so that
its differential is not zero. -/
theorem dolbeaultCdga_nontrivial :
    (ε : Coeff[ε]) ∈ (dolbeaultCdga dbar).gr 1 ∧ (ε : Coeff[ε]) ≠ 0 ∧
      (dolbeaultCdga dbar).d (inl (X 2)) = ε := by
  refine ⟨mem_dolbeaultGr.2 ⟨.inr rfl, .inl rfl⟩, fun h ↦ ?_, ?_⟩
  · simpa using congrArg TrivSqZeroExt.snd h
  · rw [dolbeaultCdga_d]
    simp

/-- The target is not concentrated in degree zero: `ε x` is a nonzero element of degree one. It is
the differential of `z̄ x`, so that the differential of the target is not zero. -/
theorem idealForms_nontrivial : ∃ f g : axisIdeal, (f : Coeff) = X 2 * X 0 ∧ (g : Coeff) = X 0 ∧
    .mk 0 g ∈ idealForms.gr 1 ∧ FormsIn.mk 0 g ≠ 0 ∧ idealForms.d (.mk f 0) = .mk 0 g := by
  let f : axisIdeal := ⟨X 2 * X 0, mem_axisIdeal.2 ⟨X 2, 0, by simp⟩⟩
  let g : axisIdeal := ⟨X 0, mem_axisIdeal.2 ⟨1, 0, by simp⟩⟩
  refine ⟨f, g, rfl, rfl, mem_gr_ofModule.2 ⟨.inr rfl, .inl rfl⟩, fun h ↦ ?_, ?_⟩
  · exact X_ne_zero (R := ℚ) (0 : Fin 3) (congrArg (fun u ↦ (u.2 : Coeff)) h)
  · refine FormsIn.ext (by simp [formsIn]) (Subtype.ext ?_)
    simp [formsIn, idealConnection, f, g]

/-- The differential of the resolution has a part of form degree zero, the Koszul differential
`d₀`, and a part of form degree one, the connection. -/
theorem koszulForms_d_incV (c : Coeff) (v : Coeff × Coeff × Coeff) :
    (koszulForms c).d ((koszulResolution c).incV v) =
      (koszulResolution c).incV ((koszulResolution c).d₀ v) +
        (ε : Coeff[ε]) • (koszulResolution c).incV ((koszulConnection c).op v) := by
  ext1 <;> simp [formsIn, koszulResolution_incV, koszulResolution_d₀]

/-- The part of form degree one is not zero, for example on `z̄ e₁` with `e₁ = (0, 1, 0)`. -/
theorem koszulForms_formPart_ne_zero (c : Coeff) :
    (ε : Coeff[ε]) • (koszulResolution c).incV ((koszulConnection c).op (0, X 2, 0)) ≠ 0 := by
  intro h
  have h' : dbar (X 2) - c * X 1 * X 2 = 0 := by
    simpa [koszulResolution_incV, koszulConnection] using congrArg (fun u ↦ u.2.2.1) h
  simpa using congrArg (eval 0) h'

/-- If `c` is not zero, then the part of form degree one is not zero on the generator `e₁`. -/
theorem koszulForms_formPart_generator_ne_zero {c : Coeff} (hc : c ≠ 0) :
    (ε : Coeff[ε]) • (koszulResolution c).incV ((koszulConnection c).op (0, 1, 0)) ≠ 0 := by
  intro h
  have h' : dbar 1 - c * X 1 * 1 = 0 := by
    simpa [koszulResolution_incV, koszulConnection] using congrArg (fun u ↦ u.2.2.1) h
  simp [hc] at h'

/-- The map `p[1]` of the shifted modules, where `p` is the Koszul resolution. -/
noncomputable abbrev shiftedResolution (c : Coeff) :
    Shift (dolbeaultCdga dbar) (FormsIn (Coeff × Coeff × Coeff)) →ₗ[Coeff[ε]]
      Shift (dolbeaultCdga dbar) (FormsIn axisIdeal) :=
  shiftHom (dolbeaultCdga dbar) (koszulResolution c).p

/-- **The main theorems for an algebra of forms with a nonzero differential.** Let `ℓ` be the
`L∞`-algebroid of the vector fields `f ∂ₓ`, where `f` is a form with values in `(x, y)`.

* For each `c` there is an `L∞`-algebroid on the Koszul complex whose unary bracket is the total
  differential given by `c`, and for which the resolution is a strict morphism to `ℓ`. It has no
  higher anchors and no brackets with more than three inputs.
* For each `c` the simplicial set of these structures is a contractible Kan complex.
* For two such structures, for the parameters `c` and `c'`, the simplicial set of comparisons over
  `ℓ` is a contractible Kan complex, there is a comparison, and the first component of every
  comparison is a quasi-isomorphism. -/
theorem adapted_transfer_and_independence :
    ∃ ℓ : LInfAlgebroid idealForms.shift.toGrModule, ∃ hℓ : vectorFields.IsShift ℓ,
      (∀ c, ∃ s : LInfAlgebroid (koszulForms c).shift.toGrModule,
        (∀ x, s.q (ι _ x) = (koszulForms c).shift.d x) ∧ s.StrictAnchor ∧
        (∀ n > 3, ∀ w ∈ ar (koszulForms c).shift.gr n, s.q w = 0) ∧
        IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid (shiftedResolution c)) ∧
      (∀ c, IsContractibleKan
        (structSSet (koszulForms c).shift ℓ hℓ.q_eq_d (shiftedResolution c))) ∧
      ∀ (c c' : Coeff) (s : LInfAlgebroid (koszulForms c).shift.toGrModule)
        (s' : LInfAlgebroid (koszulForms c').shift.toGrModule)
        (hs : ∀ x, s.q (ι _ x) = (koszulForms c).shift.d x)
        (hs' : ∀ x, s'.q (ι _ x) = (koszulForms c').shift.d x)
        (_ : IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid (shiftedResolution c))
        (_ : IsStrictHom s'.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid (shiftedResolution c')),
        IsContractibleKan (homSSet hs hs' idealForms.shift (shiftedResolution c)
          (shiftedResolution c')) ∧
        (∃ F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid,
          ∀ w, shiftedResolution c' (F.F w) = shiftedResolution c (letter _ w)) ∧
        ∀ F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid,
          (∀ w, shiftedResolution c' (F.F w) = shiftedResolution c (letter _ w)) →
            IsQuasiIso (koszulForms c).shift (koszulForms c').shift (F.F ∘ₗ ι _) := by
  have h := isFormAlgebra_dolbeaultCdga dbar
  obtain ⟨ℓ, hℓ⟩ := vectorFields.exists_isShift
  exact ⟨ℓ, hℓ, fun c ↦ exists_adapted_transfer_strict h hℓ (koszulResolution c),
    fun c ↦ isContractibleKan_adapted_structures h hℓ (koszulResolution c),
    fun c c' _ _ hs hs' hp hp' ↦
      ⟨isContractibleKan_adapted_comparisons h hℓ (koszulResolution c) (koszulResolution c')
        hs hs' hp hp',
      exists_adapted_comparison h (koszulResolution c) (koszulResolution c') hs hs' hp hp'⟩⟩

end Example

end DolbeaultExample

#print axioms DolbeaultExample.adapted_transfer_and_independence
