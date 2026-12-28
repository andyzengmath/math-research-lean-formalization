module

public import HolFol.Transfer
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Algebra.Module.Projective

/-!
# Adapted resolutions

This is the algebraic form of the adapted cohesive resolutions of Definition `def:adapted`. In the
paper, `A` is the Dolbeault algebra, `A₀` is the algebra of smooth functions, `V` is the graded
module of sections of a graded vector bundle, and `L₀` is the module of sections of `C^∞ ⊗ 𝓕`. The
dg modules `E = A ⊗ V` and `L = A ⊗ L₀`, where `V` lies in the degrees `-r, …, 0` and `L₀` in degree
`0`. The definition below has a parameter `t` for the degree of `L₀`, since we use it for these
modules (`t = 0`) and for the shifted modules `E[1]` and `L[1]` (`t = -1`).

The hypothesis is that the augmented complex `V → L₀` of form degree zero is exact. We prove that
the kernel of `p : E → L`, with the filtration by form degree, has acyclic graded pieces
(`HolFol.AdaptedResolution.acyclic_kerFil`). This uses that `A` is flat over `A₀`. Two
theorems follow from this:

* `HolFol.AdaptedResolution.exists_lInfAlgebroid`: adapted kernel transfer for a resolution of any
  `L∞`-algebroid, in the shifted convention;
* `HolFol.AdaptedResolution.relative_acyclicity`: the algebraic form of Lemma
  `lem:relative-acyclicity`.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
variable (A₀ : Type*) [CommRing A₀] [Algebra k A₀] [Algebra A₀ A] [IsScalarTower k A₀ A]
variable [Module A₀ W] [IsScalarTower A₀ A W] [Module A₀ M] [IsScalarTower A₀ A M]
variable (V : Type*) [AddCommGroup V] [Module A₀ V]
variable (L₀ : Type*) [AddCommGroup L₀] [Module A₀ L₀]

variable {A₀ V} in
/-- The extension `a ⊗ v ↦ a • inc v` of a linear map over `A₀` to `A ⊗ V`. -/
noncomputable def extMap (inc : V →ₗ[A₀] W) : A ⊗[A₀] V →ₗ[A₀] W :=
  TensorProduct.lift (LinearMap.mk₂ A₀ (fun a v ↦ a • inc v) (fun _ _ _ ↦ add_smul _ _ _)
    (fun _ _ _ ↦ smul_assoc _ _ _) (fun _ _ _ ↦ by rw [map_add, smul_add])
    (fun _ _ _ ↦ by rw [map_smul, smul_comm]))

variable {A₀ V} in
@[simp]
theorem extMap_tmul (inc : V →ₗ[A₀] W) (a : A) (v : V) : extMap inc (a ⊗ₜ v) = a • inc v := rfl

variable {A₀ V} in
/-- The map `a ⊗ v ↦ a • inc v`, as a linear map over `A`. -/
noncomputable def extMapA (inc : V →ₗ[A₀] W) : A ⊗[A₀] V →ₗ[A] W where
  toFun := extMap inc
  map_add' := map_add _
  map_smul' a x := by
    rw [RingHom.id_apply]
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul b v => rw [TensorProduct.smul_tmul', extMap_tmul, extMap_tmul, smul_assoc]

variable {A₀ V} in
theorem extMap_smul (inc : V →ₗ[A₀] W) (a : A) (z : A ⊗[A₀] V) :
    extMap inc (a • z) = a • extMap inc z := (extMapA inc).map_smul a z

/-- The dg algebra `𝓐` over the algebra `A₀` has the properties of the Dolbeault algebra that we
need: it has no nonzero elements of negative degree, only finitely many degrees occur, it is flat
over `A₀`, and `A₀` maps to the elements of degree zero. -/
structure Cdga.IsFormAlgebra (𝓐 : Cdga k A) : Prop where
  isNonneg : 𝓐.IsNonneg
  bounded : ∃ K : ℤ, ∀ i, K ≤ i → 𝓐.gr i = ⊥
  flat : Module.Flat A₀ A
  algebraMap_mem : ∀ a : A₀, algebraMap A₀ A a ∈ 𝓐.gr 0

section DegCut

variable {R X Y : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
variable (𝒳 : ℤ → Submodule R X) [Decomposition 𝒳] {𝒴 : ℤ → Submodule R Y} [Decomposition 𝒴]

/-- The projection of a graded module to the sum of the parts whose degrees satisfy `P`. -/
noncomputable def degCut (P : ℤ → Prop) [DecidablePred P] : X →ₗ[R] X :=
  (DirectSum.toModule R ℤ X fun i ↦ if P i then (𝒳 i).subtype else 0) ∘ₗ
    (decomposeLinearEquiv 𝒳).toLinearMap

variable {𝒳} {P : ℤ → Prop} [DecidablePred P]

theorem degCut_apply {i : ℤ} {x : X} (hx : x ∈ 𝒳 i) : degCut 𝒳 P x = if P i then x else 0 := by
  simp only [degCut, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply]
  rw [decompose_of_mem 𝒳 hx, ← lof_eq_of R, toModule_lof]
  split <;> rfl

theorem degCut_self {i : ℤ} {x : X} (hx : x ∈ 𝒳 i) : degCut 𝒳 (· = i) x = x := by
  rw [degCut_apply hx]; simp

theorem degCut_ne {i j : ℤ} {x : X} (hx : x ∈ 𝒳 i) (h : i ≠ j) : degCut 𝒳 (· = j) x = 0 := by
  rw [degCut_apply hx]; simp [h]

theorem degCut_mem_of_mem {i : ℤ} {x : X} (hx : x ∈ 𝒳 i) : degCut 𝒳 P x ∈ 𝒳 i := by
  rw [degCut_apply hx]
  split
  exacts [hx, zero_mem _]

theorem degCut_eq (i : ℤ) (x : X) : degCut 𝒳 (· = i) x = decompose 𝒳 x i := by
  induction x using Decomposition.inductionOn 𝒳 with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, decompose_add, DirectSum.add_apply]; rfl
  | @homogeneous j x =>
    rcases eq_or_ne j i with rfl | h
    · rw [degCut_self x.2, decompose_of_mem_same 𝒳 x.2]
    · rw [degCut_ne x.2 h, decompose_of_mem_ne 𝒳 x.2 h]

theorem degCut_mem (i : ℤ) (x : X) : degCut 𝒳 (· = i) x ∈ 𝒳 i := by
  rw [degCut_eq]; exact ((decompose 𝒳 x) i).2

/-- An element lies in a submodule if its homogeneous components do. -/
theorem mem_of_degCut_mem {S : Type*} [SetLike S X] [AddSubmonoidClass S X] {s : S} {x : X}
    (h : ∀ i, degCut 𝒳 (· = i) x ∈ s) : x ∈ s := by
  classical
  rw [← sum_support_decompose 𝒳 x]
  exact sum_mem fun i _ ↦ by rw [← degCut_eq]; exact h i

/-- A homogeneous linear map commutes with the projections to the homogeneous parts. -/
theorem map_degCut_eq {f : X →ₗ[R] Y} {m : ℤ} (hf : ∀ i, ∀ x ∈ 𝒳 i, f x ∈ 𝒴 (i + m)) (i : ℤ)
    (x : X) : f (degCut 𝒳 (· = i) x) = degCut 𝒴 (· = i + m) (f x) := by
  induction x using Decomposition.inductionOn 𝒳 with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous j x =>
    rcases eq_or_ne j i with rfl | h
    · rw [degCut_self x.2, degCut_self (hf j x x.2)]
    · rw [degCut_ne x.2 h, degCut_ne (hf j x x.2) (fun e ↦ h (add_right_cancel e)), map_zero]

end DegCut

/-- The actions of `k` and `A₀` on an `A`-module form a tower. -/
theorem isScalarTower_base (k A A₀ W : Type*) [CommRing k] [Ring A] [Algebra k A] [CommRing A₀]
    [Algebra k A₀] [Algebra A₀ A] [IsScalarTower k A₀ A] [AddCommGroup W] [Module k W] [Module A W]
    [IsScalarTower k A W] [Module A₀ W] [IsScalarTower A₀ A W] : IsScalarTower k A₀ W where
  smul_assoc r s w := by
    rw [← smul_one_smul A (r • s) w, smul_assoc r s (1 : A), smul_assoc, smul_one_smul]

namespace Cdga.IsFormAlgebra

variable {A₀} (h : 𝓐.IsFormAlgebra A₀)

include h

omit [Algebra k A₀] [IsScalarTower k A₀ A] in
theorem smul_mem_gr (r : A₀) {i : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) : r • a ∈ 𝓐.gr i := by
  rw [Algebra.smul_def, ← zero_add i]
  exact SetLike.mul_mem_graded (h.algebraMap_mem r) ha

omit [Algebra k A₀] [IsScalarTower k A₀ A] in
theorem eq_zero_of_neg {i : ℤ} (hi : i < 0) {a : A} (ha : a ∈ 𝓐.gr i) : a = 0 := by
  rwa [h.isNonneg i hi, Submodule.mem_bot] at ha

/-- The projection of `𝓐` to the parts whose degrees satisfy `P` is linear over `A₀`. -/
noncomputable def cut (P : ℤ → Prop) [DecidablePred P] : A →ₗ[A₀] A where
  toFun := degCut 𝓐.gr P
  map_add' := map_add _
  map_smul' r a := by
    simp only [RingHom.id_apply]
    induction a using Decomposition.inductionOn 𝓐.gr with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | @homogeneous j x =>
      rw [degCut_apply (h.smul_mem_gr r x.2), degCut_apply x.2]
      split
      exacts [rfl, (smul_zero r).symm]

omit [Algebra k A₀] [IsScalarTower k A₀ A] in
theorem cut_apply {P : ℤ → Prop} [DecidablePred P] (a : A) : h.cut P a = degCut 𝓐.gr P a := rfl

end Cdga.IsFormAlgebra

section PosPart

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W]
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M]

variable (W) in
/-- The part of positive form degree of a module over `𝓐`. -/
def Cdga.posPart (𝓐 : Cdga k A) : Submodule k W :=
  Submodule.span k {w | ∃ i > 0, ∃ a ∈ 𝓐.gr i, ∃ x : W, w = a • x}

variable {𝓐 : Cdga k A}

theorem Cdga.smul_mem_posPart {i : ℤ} (hi : 0 < i) {a : A} (ha : a ∈ 𝓐.gr i) (x : W) :
    a • x ∈ 𝓐.posPart W := Submodule.subset_span ⟨i, hi, a, ha, x, rfl⟩

/-- Induction for the elements of positive form degree. -/
theorem Cdga.posPart_le {S : Submodule k W} (H : ∀ i > 0, ∀ a ∈ 𝓐.gr i, ∀ x : W, a • x ∈ S) :
    𝓐.posPart W ≤ S :=
  Submodule.span_le.2 (by rintro _ ⟨i, hi, a, ha, x, rfl⟩; exact H i hi a ha x)

/-- A linear map over `A` maps elements of positive form degree to such elements. -/
theorem Cdga.map_mem_posPart (p : W →ₗ[A] M) [IsScalarTower k A W] [IsScalarTower k A M] {x : W}
    (hx : x ∈ 𝓐.posPart W) : p x ∈ 𝓐.posPart M :=
  Cdga.posPart_le (S := (𝓐.posPart M).comap (p.restrictScalars k)) (fun i hi a ha x ↦ by
    change p (a • x) ∈ 𝓐.posPart M
    rw [map_smul]; exact Cdga.smul_mem_posPart hi ha _) hx

/-- The elements of positive form degree are a submodule over `A`. -/
theorem Cdga.posPart_smul_mem [IsScalarTower k A W] (h : 𝓐.IsNonneg) (b : A) {x : W}
    (hx : x ∈ 𝓐.posPart W) : b • x ∈ 𝓐.posPart W := by
  induction b using Decomposition.inductionOn 𝓐.gr with
  | zero => rw [zero_smul]; exact zero_mem _
  | add b b' hb hb' => rw [add_smul]; exact add_mem hb hb'
  | @homogeneous j b =>
    refine Cdga.posPart_le (S := (𝓐.posPart W).comap (Algebra.lsmul k k W (b : A)))
      (fun i hi a ha x ↦ ?_) hx
    change (b : A) • a • x ∈ 𝓐.posPart W
    rw [← mul_smul]
    by_cases hj : j < 0
    · have : (b : A) = 0 := by simpa [h j hj] using b.2
      rw [this, zero_mul, zero_smul]; exact zero_mem _
    · exact Cdga.smul_mem_posPart (by omega) (SetLike.mul_mem_graded b.2 ha) x

theorem Cdga.degCut_mem_posPart [IsScalarTower k A W] {𝓦 : GrModule 𝓐 W} (m : ℤ) {x : W}
    (hx : x ∈ 𝓐.posPart W) : degCut 𝓦.gr (· = m) x ∈ 𝓐.posPart W :=
  Cdga.posPart_le (S := (𝓐.posPart W).comap (degCut 𝓦.gr (· = m))) (fun i hi a ha x ↦ by
    change x ∈ ((𝓐.posPart W).comap (degCut 𝓦.gr (· = m))).comap (Algebra.lsmul k k W a)
    exact FilModule.apply_mem_of_homogeneous 𝓦.gr (f := LinearMap.id) (fun j x hx ↦ by
      change degCut 𝓦.gr (· = m) (a • x) ∈ 𝓐.posPart W
      rw [degCut_apply (𝓦.smul_mem ha hx)]
      split
      exacts [Cdga.smul_mem_posPart hi ha x, zero_mem _]) x) hx

end PosPart

/-- An adapted resolution `p : 𝓦 → 𝓜`. The module `𝓦` is the extension of a graded projective module
`V` over `A₀`, which lies in the degrees `t-r, …, t`, and `𝓜` is the extension of a module `L₀` over
`A₀`, which lies in degree `t`. The differential of `𝓦` is `d₀` up to terms of positive form degree,
`p` is the extension of `p₀`, and the augmented complex `0 → V ^ (t-r) → ⋯ → V ^ t → L₀ → 0` is
exact. That `𝓜` is the extension of `L₀` is a hypothesis; in the paper it is a property of the
Dolbeault realization of the foliation. -/
structure AdaptedResolution (t : ℤ) (𝓦 : DGModule 𝓐 W) (𝓜 : DGModule 𝓐 M) where
  /-- The length of the resolution. -/
  r : ℕ
  /-- The homogeneous parts of `V`. -/
  gr : ℤ → Submodule A₀ V
  [decomposition : Decomposition gr]
  gr_eq_bot : ∀ i : ℤ, i < t - r ∨ t < i → gr i = ⊥
  projective : ∀ i, Module.Projective A₀ (gr i)
  /-- The inclusion of `V` into `W`. -/
  incV : V →ₗ[A₀] W
  incV_mem : ∀ {i v}, v ∈ gr i → incV v ∈ 𝓦.gr i
  bijective_incV : Function.Bijective (extMap (A := A) incV)
  /-- The inclusion of `L₀` into `M`. -/
  incL : L₀ →ₗ[A₀] M
  incL_mem : ∀ l, incL l ∈ 𝓜.gr t
  bijective_incL : Function.Bijective (extMap (A := A) incL)
  /-- The part of form degree zero of the differential. -/
  d₀ : V →ₗ[A₀] V
  d₀_mem : ∀ {i v}, v ∈ gr i → d₀ v ∈ gr (i + 1)
  /-- The differential of `𝓦` is `d₀` up to terms of positive form degree. -/
  d_incV : ∀ v, 𝓦.d (incV v) - incV (d₀ v) ∈
    Submodule.span k {w | ∃ i > 0, ∃ a ∈ 𝓐.gr i, ∃ x : W, w = a • x}
  /-- The augmentation. -/
  p₀ : V →ₗ[A₀] L₀
  p₀_eq_zero : ∀ {i v}, i ≠ t → v ∈ gr i → p₀ v = 0
  p₀_surjective : Function.Surjective p₀
  p₀_d₀ : ∀ v, p₀ (d₀ v) = 0
  exact_p₀ : ∀ v ∈ gr t, p₀ v = 0 → ∃ u ∈ gr (t - 1), d₀ u = v
  d₀_d₀ : ∀ v, d₀ (d₀ v) = 0
  exact_d₀ : ∀ i < t, ∀ v ∈ gr i, d₀ v = 0 → ∃ u ∈ gr (i - 1), d₀ u = v
  /-- The resolution. -/
  p : W →ₗ[A] M
  p_incV : ∀ v, p (incV v) = incL (p₀ v)
  p_d : ∀ x, p (𝓦.d x) = 𝓜.d (p x)

attribute [instance] AdaptedResolution.decomposition

namespace AdaptedResolution

variable {A₀ V L₀} {t : ℤ} {𝓦 : DGModule 𝓐 W} {𝓜 : DGModule 𝓐 M}
  (R : AdaptedResolution A₀ V L₀ t 𝓦 𝓜)

omit [IsScalarTower k A W] [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
theorem p_smul_incV (a : A) (v : V) : R.p (a • R.incV v) = a • R.incL (R.p₀ v) := by
  rw [map_smul, R.p_incV]

/-- The isomorphism `A ⊗ V ≃ W`. -/
noncomputable def equivW : A ⊗[A₀] V ≃ₗ[A₀] W :=
  LinearEquiv.ofBijective (extMap R.incV) R.bijective_incV

/-- The isomorphism `A ⊗ L₀ ≃ M`. -/
noncomputable def equivM : A ⊗[A₀] L₀ ≃ₗ[A₀] M :=
  LinearEquiv.ofBijective (extMap R.incL) R.bijective_incL

omit [IsScalarTower k A W] [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
theorem equivW_tmul (a : A) (v : V) : R.equivW (a ⊗ₜ v) = a • R.incV v := rfl

omit [IsScalarTower k A W] [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
theorem equivM_tmul (a : A) (l : L₀) : R.equivM (a ⊗ₜ l) = a • R.incL l := rfl

omit [IsScalarTower k A W] [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
theorem equivW_symm_smul (a : A) (v : V) : R.equivW.symm (a • R.incV v) = a ⊗ₜ v := by
  rw [LinearEquiv.symm_apply_eq, equivW_tmul]

omit [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
/-- To show that an element of `A` times an element of `V` lies in a submodule, it is enough to
consider the homogeneous components. -/
theorem smul_incV_mem {S : Submodule k W} {a : A} {v : V}
    (H : ∀ i j, degCut 𝓐.gr (· = i) a • R.incV (degCut R.gr (· = j) v) ∈ S) : a • R.incV v ∈ S := by
  have h1 : ∀ i, degCut 𝓐.gr (· = i) a • R.incV v ∈ S := fun i ↦ by
    have : v ∈ (S.toAddSubmonoid.comap (DistribSMul.toAddMonoidHom W (degCut 𝓐.gr (· = i) a))).comap
        R.incV.toAddMonoidHom := mem_of_degCut_mem (𝒳 := R.gr) fun j ↦ H i j
    exact this
  have : a ∈ S.comap ((LinearMap.toSpanSingleton A W (R.incV v)).restrictScalars k) :=
    mem_of_degCut_mem (𝒳 := 𝓐.gr) fun i ↦ h1 i
  exact this

omit [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
/-- Induction for elements of `W`. -/
theorem mem_of_smul_incV_mem {S : Submodule k W}
    (H : ∀ i j, ∀ a ∈ 𝓐.gr i, ∀ v ∈ R.gr j, a • R.incV v ∈ S) (x : W) : x ∈ S := by
  obtain ⟨z, rfl⟩ := R.equivW.surjective x
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul a v =>
    exact R.smul_incV_mem fun i j ↦ H i j _ (degCut_mem i a) _ (degCut_mem j v)

omit [IsScalarTower k A W] [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
theorem smul_incV_mem_gr {i j : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) {v : V} (hv : v ∈ R.gr j) :
    a • R.incV v ∈ 𝓦.gr (i + j) := 𝓦.smul_mem ha (R.incV_mem hv)

omit [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
/-- Induction for homogeneous elements of `W`. -/
theorem mem_of_mem_gr {m : ℤ} {x : W} (hx : x ∈ 𝓦.gr m) {S : Submodule k W}
    (H : ∀ i j, i + j = m → ∀ a ∈ 𝓐.gr i, ∀ v ∈ R.gr j, a • R.incV v ∈ S) : x ∈ S := by
  have : x ∈ S.comap (degCut 𝓦.gr (· = m)) := R.mem_of_smul_incV_mem (fun i j a ha v hv ↦ by
    rw [Submodule.mem_comap, degCut_apply (R.smul_incV_mem_gr ha hv)]
    split
    · exact H i j ‹_› a ha v hv
    · exact zero_mem _) x
  rwa [Submodule.mem_comap, degCut_self hx] at this

omit [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
/-- Two linear maps on `W` agree if they agree on the products of homogeneous elements of `A` and
`V`. -/
theorem hom_ext_smul_incV {X : Type*} [AddCommGroup X] [Module k X] {f g : W →ₗ[k] X}
    (H : ∀ i j, ∀ a ∈ 𝓐.gr i, ∀ v ∈ R.gr j, f (a • R.incV v) = g (a • R.incV v)) (x : W) :
    f x = g x :=
  R.mem_of_smul_incV_mem (S := LinearMap.eqLocus f g) H x

omit [IsScalarTower k A W] [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
theorem p₀_mem_gr {j : ℤ} {v : V} (hv : v ∈ R.gr j) (a : A) {i : ℤ} (ha : a ∈ 𝓐.gr i) :
    a • R.incL (R.p₀ v) ∈ 𝓜.gr (i + j) := by
  rcases eq_or_ne j t with rfl | hj
  · exact 𝓜.smul_mem ha (R.incL_mem _)
  · rw [R.p₀_eq_zero hj hv, map_zero, smul_zero]; exact zero_mem _

/-- The operator on `W` which applies `ρ` to the coefficients in `A`. -/
noncomputable def opA (ρ : A →ₗ[A₀] A) : W →ₗ[k] W where
  toFun x := R.equivW (LinearMap.rTensor V ρ (R.equivW.symm x))
  map_add' x y := by simp only [map_add]
  map_smul' r x := by
    have := isScalarTower_base k A A₀ W
    have e : ∀ y : W, r • y = algebraMap k A₀ r • y := fun y ↦ (algebraMap_smul A₀ r y).symm
    rw [RingHom.id_apply, e, e, map_smul, map_smul, map_smul]

/-- The operator on `W` which applies `f` to the elements of `V`. -/
noncomputable def opV (f : V →ₗ[A₀] V) : W →ₗ[k] W where
  toFun x := R.equivW (LinearMap.lTensor A f (R.equivW.symm x))
  map_add' x y := by simp only [map_add]
  map_smul' r x := by
    have := isScalarTower_base k A A₀ W
    have e : ∀ y : W, r • y = algebraMap k A₀ r • y := fun y ↦ (algebraMap_smul A₀ r y).symm
    rw [RingHom.id_apply, e, e, map_smul, map_smul, map_smul]

omit [IsScalarTower k A M] in
theorem opA_smul_incV (ρ : A →ₗ[A₀] A) (a : A) (v : V) :
    R.opA ρ (a • R.incV v) = ρ a • R.incV v := by
  change R.equivW (LinearMap.rTensor V ρ (R.equivW.symm _)) = _
  rw [equivW_symm_smul, LinearMap.rTensor_tmul, equivW_tmul]

omit [IsScalarTower k A M] in
theorem opV_smul_incV (f : V →ₗ[A₀] V) (a : A) (v : V) :
    R.opV f (a • R.incV v) = a • R.incV (f v) := by
  change R.equivW (LinearMap.lTensor A f (R.equivW.symm _)) = _
  rw [equivW_symm_smul, LinearMap.lTensor_tmul, equivW_tmul]

omit [IsScalarTower k A M] in
theorem opV_equivW (f : V →ₗ[A₀] V) (z : A ⊗[A₀] V) :
    R.opV f (R.equivW z) = R.equivW (LinearMap.lTensor A f z) := by
  change R.equivW (LinearMap.lTensor A f (R.equivW.symm _)) = _
  rw [LinearEquiv.symm_apply_apply]

omit [IsScalarTower k A W] [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
theorem p_equivW (z : A ⊗[A₀] V) :
    R.p (R.equivW z) = R.equivM (LinearMap.lTensor A R.p₀ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a v => rw [LinearMap.lTensor_tmul, equivM_tmul, equivW_tmul, p_smul_incV]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

omit [IsScalarTower k A W] [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
theorem lTensor_p₀_eq_zero {x : W} (hx : R.p x = 0) :
    LinearMap.lTensor A R.p₀ (R.equivW.symm x) = 0 := by
  apply R.equivM.injective
  rw [← p_equivW, LinearEquiv.apply_symm_apply, hx, map_zero]

omit [IsScalarTower k A W] [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
/-- The homogeneous components of an element of the kernel of `p₀` lie in the kernel. -/
theorem p₀_degCut {v : V} (hv : R.p₀ v = 0) (j : ℤ) : R.p₀ (degCut R.gr (· = j) v) = 0 := by
  rcases eq_or_ne j t with rfl | hj
  · have e : R.p₀ ∘ₗ degCut R.gr (· = j) = R.p₀ := hom_ext_of_mem (𝒲 := R.gr) fun i v hv ↦ by
      rw [LinearMap.comp_apply]
      rcases eq_or_ne i j with rfl | hi
      · rw [degCut_self hv]
      · rw [degCut_ne hv hi, map_zero, R.p₀_eq_zero hi hv]
    exact (LinearMap.congr_fun e v).trans hv
  · exact R.p₀_eq_zero hj (degCut_mem j v)

/-- The filtration by form degree of the kernel of `p`: the span of the products `a v`, where `a` is
a homogeneous element of `A` of degree at least `q` and `v` is a homogeneous element of `V` in the
kernel of the augmentation. -/
def relFil (q : ℤ) : Submodule k W :=
  Submodule.span k {w | ∃ i j, q ≤ i ∧ ∃ a ∈ 𝓐.gr i, ∃ v ∈ R.gr j, R.p₀ v = 0 ∧ w = a • R.incV v}

omit [IsScalarTower k A W] [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
theorem mem_relFil {q i j : ℤ} (hq : q ≤ i) {a : A} (ha : a ∈ 𝓐.gr i) {v : V}
    (hv : v ∈ R.gr j) (hv0 : R.p₀ v = 0) : a • R.incV v ∈ R.relFil q :=
  Submodule.subset_span ⟨i, j, hq, a, ha, v, hv, hv0, rfl⟩

omit [IsScalarTower k A W] [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
/-- Induction for the elements of `relFil q`. -/
theorem relFil_le_of {q : ℤ} {S : Submodule k W}
    (H : ∀ i j, q ≤ i → ∀ a ∈ 𝓐.gr i, ∀ v ∈ R.gr j, R.p₀ v = 0 → a • R.incV v ∈ S) :
    R.relFil q ≤ S :=
  Submodule.span_le.2 (by
    rintro _ ⟨i, j, hq, a, ha, v, hv, hv0, rfl⟩
    exact H i j hq a ha v hv hv0)

omit [IsScalarTower k A W] [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
theorem relFil_anti {q q' : ℤ} (hq : q ≤ q') : R.relFil q' ≤ R.relFil q :=
  R.relFil_le_of fun _ _ hi _ ha _ hv hv0 ↦ R.mem_relFil (hq.trans hi) ha hv hv0

omit [IsScalarTower k A M] in
/-- An operator `ρ` on `A`, which preserves the degree and is zero in the degrees below `q`, maps
the kernel of `p` to `relFil q`. This uses that the tensor product is right exact. -/
theorem opA_mem_relFil {q : ℤ} {ρ : A →ₗ[A₀] A}
    (hρ : ∀ i, ∀ a ∈ 𝓐.gr i, ρ a ∈ 𝓐.gr i ∧ (i < q → ρ a = 0)) {x : W}
    (hx : R.p x = 0) : R.opA ρ x ∈ R.relFil q := by
  obtain ⟨w, hw⟩ := (lTensor_exact A (LinearMap.exact_subtype_ker_map R.p₀) R.p₀_surjective _).1
    (R.lTensor_p₀_eq_zero hx)
  have key : ∀ w : A ⊗[A₀] LinearMap.ker R.p₀,
      R.equivW (LinearMap.lTensor A (LinearMap.ker R.p₀).subtype w) ∈
        (R.relFil q).comap (R.opA ρ) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
    | tmul a v =>
      rw [LinearMap.lTensor_tmul, equivW_tmul]
      refine R.smul_incV_mem fun i j ↦ ?_
      rw [Submodule.mem_comap, opA_smul_incV]
      obtain ⟨h1, h2⟩ := hρ i _ (degCut_mem i a)
      by_cases hi : i < q
      · rw [h2 hi, zero_smul]; exact zero_mem _
      · exact R.mem_relFil (not_lt.1 hi) h1 (degCut_mem j _)
          (R.p₀_degCut (LinearMap.mem_ker.1 v.2) j)
  have := key w
  rwa [hw, LinearEquiv.apply_symm_apply] at this

omit [IsScalarTower k A W] [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
/-- The kernel of the augmentation, with the differential `d₀`, is exact. -/
theorem exact_ker_p₀ :
    Function.Exact (R.d₀ ∘ₗ (LinearMap.ker R.p₀).subtype) (R.d₀.prod R.p₀) := by
  intro v
  constructor
  · intro hv
    have h1 : R.d₀ v = 0 := congrArg Prod.fst hv
    have h2 : R.p₀ v = 0 := congrArg Prod.snd hv
    suffices v ∈ LinearMap.range (R.d₀ ∘ₗ (LinearMap.ker R.p₀).subtype) from this
    refine mem_of_degCut_mem (𝒳 := R.gr) fun j ↦ ?_
    have hj := degCut_mem (𝒳 := R.gr) j v
    have hp := R.p₀_degCut h2 j
    have hd : R.d₀ (degCut R.gr (· = j) v) = 0 := by
      rw [map_degCut_eq (𝒴 := R.gr) (m := 1) (fun i x hx ↦ R.d₀_mem hx), h1, map_zero]
    generalize degCut R.gr (· = j) v = y at hj hp hd
    have key : ∀ u ∈ R.gr (j - 1), j ≤ t → R.d₀ u = y →
        y ∈ LinearMap.range (R.d₀ ∘ₗ (LinearMap.ker R.p₀).subtype) := fun u hu hjt e ↦
      ⟨⟨u, R.p₀_eq_zero (by omega) hu⟩, e⟩
    rcases lt_trichotomy j t with hj' | rfl | hj'
    · obtain ⟨u, hu, e⟩ := R.exact_d₀ j hj' y hj hd
      exact key u hu hj'.le e
    · obtain ⟨u, hu, e⟩ := R.exact_p₀ y hj hp
      exact key u hu le_rfl e
    · rw [R.gr_eq_bot j (.inr hj'), Submodule.mem_bot] at hj
      rw [hj]; exact zero_mem _
  · rintro ⟨u, rfl⟩
    exact Prod.ext (R.d₀_d₀ _) (R.p₀_d₀ _)

omit [IsScalarTower k A M] in
/-- An element of the kernel of `p` which is closed for `1 ⊗ d₀` is exact for it in the kernel of
`p`. This uses that `A` is flat over `A₀`. -/
theorem exists_opV_eq (h : 𝓐.IsFormAlgebra A₀) {x : W} (hx : R.p x = 0) (hx' : R.opV R.d₀ x = 0) :
    ∃ y, R.p y = 0 ∧ R.opV R.d₀ y = x := by
  have := h.flat
  have h1 : LinearMap.lTensor A R.d₀ (R.equivW.symm x) = 0 :=
    R.equivW.injective (by rw [map_zero]; exact hx')
  have h2 := R.lTensor_p₀_eq_zero hx
  have h3 : LinearMap.lTensor A (R.d₀.prod R.p₀) (R.equivW.symm x) = 0 := by
    have e : R.d₀.prod R.p₀ = LinearMap.inl A₀ V L₀ ∘ₗ R.d₀ + LinearMap.inr A₀ V L₀ ∘ₗ R.p₀ := by
      ext v <;> simp
    rw [e, LinearMap.lTensor_add, LinearMap.add_apply, LinearMap.lTensor_comp_apply,
      LinearMap.lTensor_comp_apply, h1, h2, map_zero, map_zero, add_zero]
  obtain ⟨w, hw⟩ := (Module.Flat.lTensor_exact A R.exact_ker_p₀ _).1 h3
  refine ⟨R.equivW (LinearMap.lTensor A (LinearMap.ker R.p₀).subtype w), ?_, ?_⟩
  · rw [p_equivW, ← LinearMap.lTensor_comp_apply, LinearMap.comp_ker_subtype,
      LinearMap.lTensor_zero, LinearMap.zero_apply, map_zero]
  · rw [opV_equivW, ← LinearMap.lTensor_comp_apply, hw, LinearEquiv.apply_symm_apply]

omit [IsScalarTower k A M] in
/-- An element of positive form degree in the kernel of an adapted resolution lies in the first step
of the filtration of the kernel. -/
theorem mem_relFil_one (h : 𝓐.IsFormAlgebra A₀) {x : W}
    (hx : x ∈ 𝓐.posPart W) (hp : R.p x = 0) : x ∈ R.relFil 1 := by
  have h2 := R.opA_mem_relFil (q := 1) (ρ := h.cut (0 < ·))
    (fun i a ha ↦ ⟨degCut_mem_of_mem ha, fun hi ↦ by
      rw [h.cut_apply, degCut_apply ha, ite_eq_right (by omega)]⟩) hp
  have h4 : 𝓐.posPart W ≤ LinearMap.eqLocus (R.opA (h.cut (0 < ·))) LinearMap.id := by
    refine Cdga.posPart_le fun i hi a ha x ↦ ?_
    refine R.hom_ext_smul_incV (f := R.opA (h.cut (0 < ·)) ∘ₗ Algebra.lsmul k k W a)
      (g := Algebra.lsmul k k W a) (fun i' j a' ha' v hv ↦ ?_) x
    simp only [LinearMap.comp_apply, Algebra.lsmul_coe]
    rw [← mul_smul, opA_smul_incV]
    by_cases hi' : i' < 0
    · rw [h.eq_zero_of_neg hi' ha', mul_zero, map_zero]
    · rw [h.cut_apply, degCut_apply (SetLike.mul_mem_graded ha ha'), ite_eq_left (by omega)]
  have h3 : R.opA (h.cut (0 < ·)) x = x := h4 hx
  rwa [h3] at h2

omit [IsScalarTower k A M] in
/-- On the kernel of the augmentation, the differential of `𝓦` is `d₀` up to elements of the kernel
of `p` of positive form degree. -/
theorem d_incV_sub_mem (h : 𝓐.IsFormAlgebra A₀) {v : V} (hv : R.p₀ v = 0) :
    𝓦.d (R.incV v) - R.incV (R.d₀ v) ∈ R.relFil 1 :=
  R.mem_relFil_one h (R.d_incV v) (by
    rw [map_sub, R.p_d, R.p_incV, R.p_incV, R.p₀_d₀, hv, map_zero, map_zero, sub_zero])

omit [Algebra k A₀] [IsScalarTower k A₀ A] in
theorem relFil_le (q : ℤ) : R.relFil q ≤ LinearMap.ker (R.p.restrictScalars k) :=
  R.relFil_le_of fun i j hq a ha v hv hv0 ↦ by
    change R.p (a • R.incV v) = 0
    rw [p_smul_incV, hv0, map_zero, smul_zero]

omit [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
theorem smul_mem_relFil {q i : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) {x : W}
    (hx : x ∈ R.relFil q) : a • x ∈ R.relFil (i + q) := by
  have key : R.relFil q ≤ (R.relFil (i + q)).comap (Algebra.lsmul k k W a) :=
    R.relFil_le_of fun i' j hq a' ha' v hv hv0 ↦ by
      change a • a' • R.incV v ∈ R.relFil (i + q)
      rw [← mul_smul]
      exact R.mem_relFil (by omega) (SetLike.mul_mem_graded ha ha') hv hv0
  exact key hx

omit [IsScalarTower k A W] [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
theorem degCut_mem_relFil {q : ℤ} (m : ℤ) {x : W} (hx : x ∈ R.relFil q) :
    degCut 𝓦.gr (· = m) x ∈ R.relFil q := by
  have key : R.relFil q ≤ (R.relFil q).comap (degCut 𝓦.gr (· = m)) :=
    R.relFil_le_of fun i j hq a ha v hv hv0 ↦ by
      rw [Submodule.mem_comap, degCut_apply (R.smul_incV_mem_gr ha hv)]
      split
      exacts [R.mem_relFil hq ha hv hv0, zero_mem _]
  exact key hx

omit [IsScalarTower k A M] in
/-- On `relFil i` the differential of `𝓦` is `± 1 ⊗ d₀` up to elements of higher form degree. -/
theorem d_smul_incV_sub_mem (h : 𝓐.IsFormAlgebra A₀) {i j : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) {v : V}
    (hv : v ∈ R.gr j) (hv0 : R.p₀ v = 0) :
    𝓦.d (a • R.incV v) - i.negOnePow • (a • R.incV (R.d₀ v)) ∈ R.relFil (i + 1) := by
  have e : 𝓦.d (a • R.incV v) - i.negOnePow • (a • R.incV (R.d₀ v)) = 𝓐.d a • R.incV v +
      i.negOnePow • (a • (𝓦.d (R.incV v) - R.incV (R.d₀ v))) := by
    rw [𝓦.d_smul ha, smul_sub, smul_sub]; abel
  rw [e]
  refine add_mem (R.mem_relFil le_rfl (𝓐.d_mem ha) hv hv0) (units_smul_mem _ _ ?_)
  have key : R.relFil 1 ≤ (R.relFil (i + 1)).comap (Algebra.lsmul k k W a) :=
    R.relFil_le_of fun i' j' hi' a' ha' v' hv' hv0' ↦ by
      change a • a' • R.incV v' ∈ R.relFil (i + 1)
      rw [← mul_smul]
      exact R.mem_relFil (by omega) (SetLike.mul_mem_graded ha ha') hv' hv0'
  exact key (R.d_incV_sub_mem h hv0)

omit [IsScalarTower k A M] in
theorem d_mem_relFil (h : 𝓐.IsFormAlgebra A₀) {q : ℤ} {x : W} (hx : x ∈ R.relFil q) :
    𝓦.d x ∈ R.relFil q := by
  have key : R.relFil q ≤ (R.relFil q).comap 𝓦.d :=
    R.relFil_le_of fun i j hq a ha v hv hv0 ↦ by
      rw [Submodule.mem_comap,
        ← sub_add_cancel (𝓦.d (a • R.incV v)) (i.negOnePow • (a • R.incV (R.d₀ v)))]
      exact add_mem (R.relFil_anti (by omega) (R.d_smul_incV_sub_mem h ha hv hv0))
        (units_smul_mem _ _ (R.mem_relFil hq ha (R.d₀_mem hv) (R.p₀_d₀ v)))
  exact key hx

/-- The graded pieces of the filtration `relFil` are acyclic. -/
theorem exists_relFil_primitive (h : 𝓐.IsFormAlgebra A₀) {m q : ℤ} {x : W} (hx : x ∈ 𝓦.gr m)
    (hxq : x ∈ R.relFil q) (hdx : 𝓦.d x ∈ R.relFil (q + 1)) :
    ∃ y ∈ 𝓦.gr (m - 1), y ∈ R.relFil q ∧ x - 𝓦.d y ∈ R.relFil (q + 1) := by
  -- `P` is the projection to the form degree `q`, and `D` is `1 ⊗ d₀`
  obtain ⟨P, hP', hP⟩ : ∃ P : W →ₗ[k] W, P = R.opA (h.cut (· = q)) ∧
      ∀ a v, P (a • R.incV v) = degCut 𝓐.gr (· = q) a • R.incV v := ⟨_, rfl, R.opA_smul_incV _⟩
  obtain ⟨D, hD', hD⟩ : ∃ D : W →ₗ[k] W, D = R.opV R.d₀ ∧
      ∀ a v, D (a • R.incV v) = a • R.incV (R.d₀ v) := ⟨_, rfl, R.opV_smul_incV _⟩
  have hsub : ∀ z ∈ R.relFil q, z - P z ∈ R.relFil (q + 1) := fun z hz ↦ by
    have key : R.relFil q ≤ (R.relFil (q + 1)).comap (LinearMap.id - P) :=
      R.relFil_le_of fun i j hq a ha v hv hv0 ↦ by
        rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply, hP]
        rcases hq.eq_or_lt with rfl | hq'
        · rw [degCut_self ha, sub_self]; exact zero_mem _
        · rw [degCut_ne ha hq'.ne', zero_smul, sub_zero]
          exact R.mem_relFil (by omega) ha hv hv0
    exact key hz
  have hb : ∀ z ∈ R.relFil (q + 1), P z = 0 := fun z hz ↦ by
    have key : R.relFil (q + 1) ≤ LinearMap.ker P :=
      R.relFil_le_of fun i j hq a ha v hv hv0 ↦ by
        rw [LinearMap.mem_ker, hP, degCut_ne ha (by omega), zero_smul]
    exact key hz
  have hc : ∀ z ∈ R.relFil q, 𝓦.d z - q.negOnePow • D (P z) ∈ R.relFil (q + 1) := fun z hz ↦ by
    have key : R.relFil q ≤ (R.relFil (q + 1)).comap (𝓦.d - q.negOnePow • (D ∘ₗ P)) :=
      R.relFil_le_of fun i j hq a ha v hv hv0 ↦ by
        rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          hP]
        have key := R.d_smul_incV_sub_mem h ha hv hv0
        rcases hq.eq_or_lt with rfl | hq'
        · rwa [degCut_self ha, hD]
        · rw [degCut_ne ha hq'.ne', zero_smul, map_zero, smul_zero, sub_zero,
            ← sub_add_cancel (𝓦.d (a • R.incV v)) (i.negOnePow • (a • R.incV (R.d₀ v)))]
          exact add_mem (R.relFil_anti (by omega) key) (units_smul_mem _ _
            (R.mem_relFil (by omega) ha (R.d₀_mem hv) (R.p₀_d₀ v)))
    exact key hz
  have hPD : ∀ z, P (D z) = D (P z) :=
    R.hom_ext_smul_incV (f := P ∘ₗ D) (g := D ∘ₗ P) fun i j a _ v _ ↦ by
      simp only [LinearMap.comp_apply, hP, hD]
  have hPP : ∀ z, P (P z) = P z :=
    R.hom_ext_smul_incV (f := P ∘ₗ P) (g := P) fun i j a _ v _ ↦ by
      simp only [LinearMap.comp_apply, hP]
      rw [degCut_self (degCut_mem q a)]
  have hDPx : D (P x) = 0 := by
    have h1 := sub_mem hdx (hc x hxq)
    rw [sub_sub_cancel] at h1
    have h2 := hb _ h1
    rw [map_units_smul, hPD, hPP] at h2
    exact (smul_eq_zero_iff_eq _).1 h2
  have hPx : P x ∈ R.relFil q := by
    have := sub_mem hxq (R.relFil_anti (by omega) (hsub x hxq))
    rwa [sub_sub_cancel] at this
  obtain ⟨y₁, hy₁, hDy₁⟩ := R.exists_opV_eq h (R.relFil_le q hPx) (by rw [← hD']; exact hDPx)
  rw [← hD'] at hDy₁
  -- project the primitive to the form degree `q`
  have hy₂ : P y₁ ∈ R.relFil q := by
    have := R.opA_mem_relFil (q := q) (ρ := h.cut (· = q)) (fun i a ha ↦
      ⟨degCut_mem_of_mem ha, fun hi ↦ by rw [h.cut_apply, degCut_ne ha hi.ne]⟩) hy₁
    rwa [← hP'] at this
  have hDy₂ : D (P y₁) = P x := by rw [← hPD, hDy₁, hPP]
  have hPy₂ : P (P y₁) = P y₁ := hPP y₁
  generalize P y₁ = y₂ at hy₂ hDy₂ hPy₂
  have h₂ := hc y₂ hy₂
  rw [hPy₂, hDy₂] at h₂
  have h₃ : x - q.negOnePow • 𝓦.d y₂ ∈ R.relFil (q + 1) := by
    have h4 := sub_mem (hsub x hxq) (units_smul_mem _ q.negOnePow h₂)
    have e : x - P x - q.negOnePow • (𝓦.d y₂ - q.negOnePow • P x) = x - q.negOnePow • 𝓦.d y₂ := by
      rcases Int.units_eq_one_or q.negOnePow with e | e <;>
        simp only [e, one_smul, Units.neg_smul] <;> abel
    rwa [e] at h4
  have hcut : 𝓦.d (degCut 𝓦.gr (· = m - 1) y₂) = degCut 𝓦.gr (· = m) (𝓦.d y₂) := by
    have := map_degCut_eq (f := 𝓦.d) (𝒴 := 𝓦.gr) (fun i x hx ↦ 𝓦.d_mem hx) (m - 1) y₂
    rwa [sub_add_cancel] at this
  refine ⟨q.negOnePow • degCut 𝓦.gr (· = m - 1) y₂, units_smul_mem _ _ (degCut_mem _ _),
    units_smul_mem _ _ (R.degCut_mem_relFil _ hy₂), ?_⟩
  have h5 := R.degCut_mem_relFil m h₃
  rwa [map_sub, degCut_self hx, map_units_smul, ← hcut, ← map_units_smul] at h5

omit [Algebra k A₀] [IsScalarTower k A₀ A] in
/-- The projection of an adapted resolution has degree zero. -/
theorem p_mem (i : ℤ) (x : W) (hx : x ∈ 𝓦.gr i) : R.p x ∈ 𝓜.gr i := by
  have : x ∈ (𝓜.gr i).comap (R.p.restrictScalars k) := R.mem_of_mem_gr hx fun j l hjl a ha v hv ↦ by
    rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, p_smul_incV, ← hjl]
    exact R.p₀_mem_gr hv a ha
  exact this

omit [IsScalarTower k A W] [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
theorem p_surjective : Function.Surjective R.p := by
  intro m
  obtain ⟨z, rfl⟩ := R.equivM.surjective m
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
  | tmul a l =>
    obtain ⟨v, rfl⟩ := R.p₀_surjective l
    exact ⟨a • R.incV v, by rw [p_smul_incV, equivM_tmul]⟩

section

universe v

omit [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
/-- The generators of the projective module `V` over `A₀` are generators of `𝓦` over `𝓐`. The index
set of the generators lies in the universe of `V`. -/
theorem exists_dualBasis {V' : Type v} [AddCommGroup V'] [Module A₀ V']
    (R : AdaptedResolution A₀ V' L₀ t 𝓦 𝓜) (h : 𝓐.IsFormAlgebra A₀) :
    ∃ 𝓑 : DualBasis.{_, _, _, v} 𝓦.toGrModule, ∀ i, t - R.r ≤ 𝓑.deg i ∧ 𝓑.deg i ≤ t := by
  classical
  choose s hs using fun j ↦ Module.projective_def'.1 (R.projective j)
  -- the coordinates on `V`
  obtain ⟨σ, hσ⟩ : ∃ σ : V' →ₗ[A₀] ((Σ j, R.gr j) →₀ A), ∀ j (v : R.gr j),
      σ v = Finsupp.mapRange.linearMap (Algebra.linearMap A₀ A)
        (Finsupp.mapDomain (fun g ↦ (⟨j, g⟩ : Σ j, R.gr j)) (s j v)) := by
    refine ⟨(DirectSum.toModule A₀ ℤ ((Σ j, R.gr j) →₀ A) fun j ↦
      Finsupp.mapRange.linearMap (Algebra.linearMap A₀ A) ∘ₗ
        Finsupp.lmapDomain A₀ A₀ (fun g ↦ (⟨j, g⟩ : Σ j, R.gr j)) ∘ₗ s j) ∘ₗ
          (decomposeLinearEquiv R.gr).toLinearMap, fun j v ↦ ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply]
    rw [decompose_coe, ← lof_eq_of A₀, toModule_lof]
    rfl
  have hσ0 : ∀ j (v : R.gr j) (i : Σ j, R.gr j), i.1 ≠ j → σ v i = 0 := fun j v i hi ↦ by
    rw [hσ, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
      Finsupp.mapDomain_of_notMem_range, map_zero]
    rintro ⟨g, rfl⟩
    exact hi rfl
  have hσ1 : ∀ j (v : R.gr j) (i : Σ j, R.gr j), σ v i ∈ 𝓐.gr 0 := fun j v i ↦ by
    rw [hσ, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply]
    exact h.algebraMap_mem _
  have hσe : ∀ v, Finsupp.linearCombination A (fun i : Σ j, R.gr j ↦ R.incV i.2) (σ v) =
      R.incV v := by
    have aux : ∀ f : (Σ j, R.gr j) →₀ A₀, Finsupp.linearCombination A
        (fun i : Σ j, R.gr j ↦ R.incV i.2)
          (Finsupp.mapRange.linearMap (Algebra.linearMap A₀ A) f) =
        Finsupp.linearCombination A₀ (fun i : Σ j, R.gr j ↦ R.incV i.2) f := by
      intro f
      induction f using Finsupp.induction_linear with
      | zero => simp only [map_zero]
      | add f g hf hg => simp only [map_add, hf, hg]
      | single i r =>
        rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
          Finsupp.linearCombination_single, Finsupp.linearCombination_single,
          Algebra.linearMap_apply, algebraMap_smul]
    intro v
    induction v using Decomposition.inductionOn R.gr with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | @homogeneous j v =>
      rw [hσ, aux, Finsupp.linearCombination_mapDomain]
      refine Eq.trans ?_ (congrArg (R.incV ∘ₗ (R.gr j).subtype) (LinearMap.congr_fun (hs j) v))
      exact (Finsupp.apply_linearCombination A₀ (R.incV ∘ₗ (R.gr j).subtype) id (s j v)).symm
  -- the coordinates on `W`
  obtain ⟨coord, hcoord⟩ : ∃ coord : W →ₗ[A] ((Σ j, R.gr j) →₀ A),
      ∀ a v, coord (a • R.incV v) = a • σ v := by
    have e : ∀ a v, extMap (A := A) σ (R.equivW.symm (a • R.incV v)) = a • σ v := fun a v ↦ by
      rw [equivW_symm_smul, extMap_tmul]
    refine ⟨{ toFun := fun x ↦ extMap σ (R.equivW.symm x)
              map_add' := fun x y ↦ by rw [map_add, map_add]
              map_smul' := fun a x ↦ ?_ }, e⟩
    rw [RingHom.id_apply]
    obtain ⟨z, rfl⟩ := R.equivW.surjective x
    induction z using TensorProduct.inductionOn with
    | tmul b v => rw [equivW_tmul, ← mul_smul, e, e, mul_smul]
    | add x y hx hy => rw [map_add, smul_add, map_add, map_add, hx, hy, map_add, map_add, smul_add]
  have hdeg : ∀ i : Σ j, R.gr j, (i.2 : V') = 0 ∨ (t - R.r ≤ i.1 ∧ i.1 ≤ t) := fun i ↦ by
    by_cases hi : t - R.r ≤ i.1 ∧ i.1 ≤ t
    · exact .inr hi
    · exact .inl ((Submodule.mem_bot A₀).1 ((R.gr_eq_bot i.1 (by omega)).le i.2.2))
  refine ⟨{
    I := Σ j, R.gr j
    e := fun i ↦ R.incV i.2
    deg := fun i ↦ if t - R.r ≤ i.1 ∧ i.1 ≤ t then i.1 else t
    coord := coord
    e_mem := fun i ↦ ?_
    coord_mem := fun {m x} hx i ↦ ?_
    sum_coord := fun x ↦ ?_ }, fun i ↦ ?_⟩
  · rcases hdeg i with hi | hi
    · rw [hi, map_zero]; exact zero_mem _
    · rw [ite_eq_left hi]; exact R.incV_mem i.2.2
  · have key : x ∈ (𝓐.gr (m - if t - R.r ≤ i.1 ∧ i.1 ≤ t then i.1 else t)).comap
        ((FunLike.evalLinearMap A ((Σ j, R.gr j) →₀ A) i ∘ₗ coord).restrictScalars k) := by
      refine R.mem_of_mem_gr hx fun l j hl a ha v hv ↦ ?_
      change coord (a • R.incV v) i ∈ 𝓐.gr (m - if t - R.r ≤ i.1 ∧ i.1 ≤ t then i.1 else t)
      rw [hcoord, _root_.smul_apply, smul_eq_mul]
      have h0 := hσ0 j ⟨v, hv⟩ i
      have h1 := hσ1 j ⟨v, hv⟩ i
      simp only at h0 h1
      rcases eq_or_ne i.1 j with hij | hij
      · by_cases hj : t - R.r ≤ j ∧ j ≤ t
        · rw [hij, ite_eq_left hj, show m - j = l + 0 by omega]
          exact SetLike.mul_mem_graded ha h1
        · rw [R.gr_eq_bot j (by omega), Submodule.mem_bot] at hv
          rw [hv, map_zero, _root_.zero_apply, mul_zero]; exact zero_mem _
      · rw [h0 hij, mul_zero]; exact zero_mem _
    exact key
  · obtain ⟨z, rfl⟩ := R.equivW.surjective x
    induction z using TensorProduct.inductionOn with
    | tmul a v => rw [equivW_tmul, hcoord, map_smul, hσe]
    | add x y hx hy => simp only [map_add, hx, hy]
  · change t - R.r ≤ (if t - R.r ≤ i.1 ∧ i.1 ≤ t then i.1 else t) ∧
      (if t - R.r ≤ i.1 ∧ i.1 ≤ t then i.1 else t) ≤ t
    split <;> omega

omit [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
/-- The source of an adapted resolution is graded projective, with generators in a bounded range of
degrees. The index set of the generators lies in the universe of `V`. -/
theorem exists_bounded_dualBasis {V' : Type v} [AddCommGroup V'] [Module A₀ V']
    (R : AdaptedResolution A₀ V' L₀ t 𝓦 𝓜) (h : 𝓐.IsFormAlgebra A₀) :
    ∃ 𝓑 : DualBasis.{_, _, _, v} 𝓦.toGrModule, 𝓑.Bounded :=
  let ⟨𝓑, h𝓑⟩ := R.exists_dualBasis h
  ⟨𝓑, _, _, h𝓑⟩

end

omit [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
theorem gr_eq_bot_of_lt (h : 𝓐.IsFormAlgebra A₀) {i : ℤ} (hi : i < t - R.r) :
    𝓦.gr i = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  refine R.mem_of_mem_gr hx fun j l hjl a ha v hv ↦ ?_
  rw [Submodule.mem_bot]
  by_cases hj : j < 0
  · rw [h.eq_zero_of_neg hj ha, zero_smul]
  · rw [R.gr_eq_bot l (by omega), Submodule.mem_bot] at hv
    rw [hv, map_zero, smul_zero]

omit [IsScalarTower k A W] [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
/-- The filtration of the kernel ends. -/
theorem exists_relFil_eq_bot (h : 𝓐.IsFormAlgebra A₀) :
    ∃ K : ℕ, R.relFil K = ⊥ := by
  obtain ⟨K, hK⟩ := h.bounded
  refine ⟨K.toNat, eq_bot_iff.2 (R.relFil_le_of fun i j hi a ha v _ _ ↦ ?_)⟩
  rw [hK i (by omega), Submodule.mem_bot] at ha
  rw [ha, zero_smul]; exact zero_mem _

omit [IsScalarTower k A M] in
/-- An element of the kernel of an adapted resolution lies in the step zero of the filtration. -/
theorem mem_relFil_zero (h : 𝓐.IsFormAlgebra A₀) {x : W} (hx : R.p x = 0) :
    x ∈ R.relFil 0 := by
  have hid : ∀ x, R.opA LinearMap.id x = x :=
    R.hom_ext_smul_incV (f := R.opA LinearMap.id) (g := LinearMap.id) fun i j a _ v _ ↦
      R.opA_smul_incV _ a v
  have := R.opA_mem_relFil (q := 0) (ρ := LinearMap.id) (fun i a ha ↦
    ⟨ha, fun hi ↦ h.eq_zero_of_neg hi ha⟩) hx
  rwa [hid] at this

/-- The kernel of an adapted resolution with the filtration by form degree. -/
noncomputable def kerFil (h : 𝓐.IsFormAlgebra A₀) : FilModule 𝓐 W where
  gr m := 𝓦.gr m ⊓ LinearMap.ker (R.p.restrictScalars k)
  fil q := R.relFil q
  d := 𝓦.d
  sgn := sg 𝓦.gr 1
  gr_le m x hx := R.mem_relFil_zero h hx.2
  fil_succ_le q := R.relFil_anti (by omega)
  smul_gr {i j a x} ha hx := ⟨𝓦.smul_mem ha hx.1, by
    have : R.p x = 0 := hx.2
    change R.p (a • x) = 0
    rw [map_smul, this, smul_zero]⟩
  smul_fil {i q a x} ha hx := by
    by_cases hi : i < 0
    · rw [h.eq_zero_of_neg hi ha, zero_smul]; exact zero_mem _
    · exact R.relFil_anti (by omega) (R.smul_mem_relFil ha hx)
  smul_fil_succ {i q a x} hi ha hx := R.relFil_anti (by omega) (R.smul_mem_relFil ha hx)
  d_gr {m x} hx := ⟨𝓦.d_mem hx.1, R.relFil_le 0 (R.d_mem_relFil h (R.mem_relFil_zero h hx.2))⟩
  d_fil _ hx := R.d_mem_relFil h hx
  sgn_apply hx := by rw [sg_apply hx.1, one_mul]
  d_smul ha _ := 𝓦.d_smul ha _
  d_d _ := 𝓦.d_d _

theorem acyclic_kerFil (h : 𝓐.IsFormAlgebra A₀) : (R.kerFil h).Acyclic := by
  intro m q x hx hxq hdx
  obtain ⟨y, hy, hyq, hxy⟩ := R.exists_relFil_primitive h hx.1 hxq
    (R.relFil_anti (by push_cast; omega) hdx)
  exact ⟨y, ⟨hy, R.relFil_le q hyq⟩, hyq, R.relFil_anti (by push_cast; omega) hxy⟩

/-- The kernel of an adapted resolution is acyclic for the filtration by form degree. -/
theorem exists_isAcyclicKernel (h : 𝓐.IsFormAlgebra A₀) :
    ∃ 𝓝 : FilModule 𝓐 W, IsAcyclicKernel 𝓦 R.p 𝓝 :=
  ⟨R.kerFil h, rfl, .rfl, R.acyclic_kerFil h, R.exists_relFil_eq_bot h⟩

/-- **Adapted kernel transfer**, in the shifted convention. Every adapted resolution `p : 𝓦 → 𝓜` of
an `L∞`-algebroid has the structure of an `L∞`-algebroid with the given differential for which `p`
is a strict morphism. If `𝓜` has no higher anchors, then `𝓦` has none either, and the brackets of
`𝓦` with more than `r + 2` inputs are zero. -/
theorem exists_lInfAlgebroid [Algebra ℚ k] (h : 𝓐.IsFormAlgebra A₀)
    (R : AdaptedResolution A₀ V L₀ (-1) 𝓦 𝓜) (ℓ : LInfAlgebroid 𝓜.toGrModule)
    (hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x) :
    ∃ s : LInfAlgebroid 𝓦.toGrModule, (∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x) ∧
      IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid R.p ∧
      (ℓ.StrictAnchor → s.StrictAnchor ∧ ∀ n > R.r + 2, ∀ c ∈ ar 𝓦.gr n, s.q c = 0) := by
  obtain ⟨𝓑, h𝓑⟩ := R.exists_dualBasis h
  obtain ⟨𝓝, h𝓝⟩ := R.exists_isAcyclicKernel h
  obtain ⟨s, hs, hp⟩ := exists_transfer h.isNonneg 𝓑 ⟨_, _, h𝓑⟩ ℓ R.p R.p_mem R.p_surjective
    (fun x ↦ by rw [R.p_d, hℓ]) h𝓝
  refine ⟨s, hs, hp, fun hQ ↦ ?_⟩
  have hsQ : s.StrictAnchor := fun a x y c ↦ by
    have e : GSym.map (R.p.restrictScalars k) hp.map_mem (ι 𝓦.gr x * (ι 𝓦.gr y * c)) =
        ι 𝓜.gr (R.p x) * (ι 𝓜.gr (R.p y) * GSym.map (R.p.restrictScalars k) hp.map_mem c) := by
      rw [map_mul, map_mul, GSym.map_ι, GSym.map_ι]; rfl
    rw [hp.map_Q, e]; exact hQ _ _ _ _
  refine ⟨hsQ, fun n hn c hc ↦ ?_⟩
  have hQ2 : ∀ a, ∀ l ≥ 2, ∀ c ∈ ar 𝓦.gr l, s.Q a c = 0 := by
    intro a l hl c hc
    induction hc using Submodule.span_induction with
    | zero => rw [map_zero]
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [map_smul, hx, smul_zero]
    | mem c hc =>
      obtain ⟨w, hw, rfl⟩ := hc
      cases hw with
      | one => simp at hl
      | cons hx hc =>
        cases hc with
        | one => simp at hl
        | cons hy hc => exact hsQ _ _ _ _
  -- the bracket with `n` inputs is multilinear
  obtain ⟨f, hf, hfh⟩ : ∃ f : GSym 𝓦.gr →ₗ[k] W,
      (∀ l, ∀ c ∈ ar 𝓦.gr l, f c = if l = n then s.q c else 0) ∧
        IsHomog (GSym.gr 𝓦.gr) 𝓦.gr 1 f := by
    refine ⟨GSym.glue fun l ↦ if l = n then s.q else 0, fun l c hc ↦ ?_,
      isHomog_glue (𝓦 := 𝓦.toGrModule) fun l ↦ ?_⟩
    · rw [GSym.glue_apply _ hc]; split <;> rfl
    · split
      exacts [s.isHomog_q, isHomog_zero _]
  have hfl : IsLin 𝓦.toGrModule 1 f := by
    intro i a ha x c
    have key : ∀ j, ∀ x ∈ 𝓦.gr j, ∀ l, ∀ c ∈ ar 𝓦.gr l,
        f (ι 𝓦.gr (a • x) * c) = (1 * i).negOnePow • a • f (ι 𝓦.gr x * c) := by
      intro j x hx l c hc
      rw [hf _ _ (ι_mul_mem_ar (𝓦.smul_mem ha hx) hc), hf _ _ (ι_mul_mem_ar hx hc)]
      split
      · rw [s.leibniz ha hx, hQ2 a l (by omega) _ (sg_mem_ar hc j), zero_smul, add_zero, one_mul]
      · rw [smul_zero, smul_zero]
    induction x using Decomposition.inductionOn 𝓦.gr with
    | zero => simp only [smul_zero, map_zero, zero_mul]
    | add x y hx hy => simp only [smul_add, map_add, add_mul, hx, hy]
    | @homogeneous j x =>
      exact LinearMap.congr_fun (hom_ext_ar (f := f ∘ₗ mulι (a • (x : W)))
        (g := (1 * i).negOnePow • (Algebra.lsmul k k W a ∘ₗ f ∘ₗ mulι (x : W)))
          fun l c hc ↦ key j x x.2 l c hc) c
  have := IsLin.eq_zero_of_deg 𝓑 (b := -1) (fun i ↦ (h𝓑 i).2) hfh hfl (n := n)
    (fun j hj ↦ R.gr_eq_bot_of_lt h (by omega)) hc
  rwa [hf n c hc, ite_eq_left rfl] at this

variable {W' V' : Type*} [AddCommGroup W'] [Module k W'] [Module A W'] [IsScalarTower k A W']
variable [Module A₀ W'] [IsScalarTower A₀ A W'] [AddCommGroup V'] [Module A₀ V']
variable {L₀' : Type*} [AddCommGroup L₀'] [Module A₀ L₀']

/-- **Relative acyclicity** (the algebraic form of Lemma `lem:relative-acyclicity`). Let
`p : 𝓦 → 𝓜` and `p' : 𝓦' → 𝓜` be adapted resolutions. The complex of the multilinear maps with `n`
inputs from `𝓦` to the kernel of `p'` is acyclic: if `f` is such a map of degree `m` and commutes
with the differentials up to the sign `(-1) ^ m`, then `f = d g - (-1) ^ (m - 1) g d` for such a map
`g` of degree `m - 1`. Here `der 𝓦.d` is the differential of the words of `𝓦`. -/
theorem relative_acyclicity [Algebra ℚ k] (h : 𝓐.IsFormAlgebra A₀) {t' : ℤ} {𝓦' : DGModule 𝓐 W'}
    (R : AdaptedResolution A₀ V L₀ t 𝓦 𝓜) (R' : AdaptedResolution A₀ V' L₀' t' 𝓦' 𝓜) (n : ℕ)
    {m : ℤ}
    {f : GSym 𝓦.gr →ₗ[k] W'} (hf : IsHomog (GSym.gr 𝓦.gr) 𝓦'.gr m f)
    (hl : IsLin 𝓦.toGrModule m f) (hn : ∀ l, l ≠ n → ∀ c ∈ ar 𝓦.gr l, f c = 0)
    (hp : ∀ c, R'.p (f c) = 0) (hd : ∀ c, 𝓦'.d (f c) = m.negOnePow • f (der 𝓦.d c)) :
    ∃ g : GSym 𝓦.gr →ₗ[k] W', IsHomog (GSym.gr 𝓦.gr) 𝓦'.gr (m - 1) g ∧
      IsLin 𝓦.toGrModule (m - 1) g ∧ (∀ l, l ≠ n → ∀ c ∈ ar 𝓦.gr l, g c = 0) ∧
      (∀ c, R'.p (g c) = 0) ∧
      ∀ c, f c = 𝓦'.d (g c) - (m - 1).negOnePow • g (der 𝓦.d c) := by
  obtain ⟨𝓑, h𝓑⟩ := R.exists_dualBasis h
  obtain ⟨𝓝, h𝓝⟩ := R'.exists_isAcyclicKernel h
  obtain ⟨K, hK⟩ := h𝓝.finite
  have hf' : f ∈ (funModule 𝓦 𝓝 n).gr m :=
    ⟨fun i x hx ↦ h𝓝.mem_gr.2 ⟨hf i x hx, hp x⟩, hl, hn⟩
  have hd' : (funModule 𝓦 𝓝 n).d f = 0 := LinearMap.ext fun c ↦ by
    rw [funModule_d_apply 𝓦 𝓝 hf', h𝓝.d_eq, hd, sub_self, LinearMap.zero_apply]
  have hK' : (funModule 𝓦 𝓝 n).fil K = ⊥ := (Submodule.eq_bot_iff _).2 fun g hg ↦
    LinearMap.ext fun c ↦ by
      have := hg c
      rwa [hK, Submodule.mem_bot] at this
  obtain ⟨g, hg, hgf⟩ := (acyclic_funModule h.isNonneg 𝓑 ⟨_, _, h𝓑⟩ h𝓝.acyclic n).exists_d_eq
    hK' hf' hd'
  refine ⟨g, fun i x hx ↦ (h𝓝.mem_gr.1 (hg.1 i x hx)).1, hg.2.1, hg.2.2, fun c ↦ ?_, fun c ↦ ?_⟩
  · induction c using Decomposition.inductionOn (GSym.gr 𝓦.gr) with
    | zero => rw [map_zero, map_zero]
    | homogeneous c => exact (h𝓝.mem_gr.1 (hg.1 _ c c.2)).2
    | add c c' h h' => rw [map_add, map_add, h, h', add_zero]
  · rw [← hgf, funModule_d_apply 𝓦 𝓝 hg, h𝓝.d_eq]

end AdaptedResolution

end HolFol
