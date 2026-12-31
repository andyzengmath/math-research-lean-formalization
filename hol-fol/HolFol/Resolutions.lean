module

public import HolFol.Derivations
public import HolFol.InjectiveAnchor
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# Resolutions of a module of derivations

Let `A` be a commutative algebra over a field `k` of characteristic zero, and let `𝔣` be a module of
derivations of `A` which is closed under the commutator, for example the module of vector fields of
a singular foliation. We use the shifted convention. A geometric resolution of `𝔣` is an
`L∞`-algebroid `X` over `A` on a graded projective module in negative degrees for which the complex
`⋯ → X ^ (-2) → X ^ (-1) → 𝔣 → 0` with the anchor as augmentation is exact
(`HolFol.LInfAlgebroidCat.IsResolution`). The modules `X ^ i` can have any rank, and the complex can
have any length.

* **Existence.** Each projective resolution of the `A`-module `𝔣` has the structure of an
  `L∞`-algebroid with the given differential and the given augmentation as anchor
  (`HolFol.exists_lInfAlgebroid_ofComplex`). In particular `𝔣` has a geometric resolution
  (`HolFol.LInfAlgebroidCat.exists_isResolution`).
* **The mapping spaces.** Let `Y` be a geometric resolution of `𝔣`, and let `X` be an `L∞`-algebroid
  on a graded projective module in negative degrees whose anchor has values in `𝔣`. Then the space
  of all `L∞`-morphisms from `X` to `Y` is a contractible Kan complex
  (`HolFol.LInfAlgebroidCat.IsResolution.isContractibleKan_mapSSet`). In particular there is an
  `L∞`-morphism from `X` to `Y` (`HolFol.LInfAlgebroidCat.IsResolution.nonempty_hom`).
* **The augmentations.** The space of `L∞`-morphisms from such an `X` to `𝔣` is a point
  (`HolFol.LInfAlgebroidCat.nonempty_unique_simplex`). So every simplex of the mapping spaces
  between geometric resolutions commutes with the augmentations
  (`HolFol.LInfAlgebroidCat.IsResolution.comp_augmentation`).
-/

@[expose] public section

universe u w

namespace HolFol

open CategoryTheory DirectSum GSym TensorProduct Simplicial Opposite

/-! ### Projective modules and exact complexes over a commutative algebra -/

section Exact

variable {k A M : Type*} {W : Type w} [CommRing k] [CommRing A] [Algebra k A]
variable [AddCommGroup W] [Module k W] [Module A W] [AddCommGroup M] [Module k M] [Module A M]

/-- Let a graded projective module over a commutative algebra in degree zero be zero in the degrees
above `b`. Then it has a dual basis with homogeneous generators of degree at most `b`. -/
theorem exists_dualBasis_of_projective (𝓦 : GrModule (Cdga.ofComm k A) W) [Module.Projective A W]
    {b : ℤ} (hb : ∀ i, b < i → 𝓦.gr i = ⊥) :
    ∃ 𝓑 : DualBasis.{_, _, _, w} 𝓦, ∀ i, 𝓑.deg i ≤ b := by
  obtain ⟨σ, hσ, hσe⟩ := exists_homogeneous_coord 𝓦.baseGr (projective_gr_of_projective 𝓦.baseGr)
  have zero {i : ℤ} (hi : b < i) {x : W} (hx : x ∈ 𝓦.gr i) : x = 0 := by
    rwa [hb i hi, Submodule.mem_bot] at hx
  refine ⟨{ I := Σ j, 𝓦.baseGr j
            e := fun i ↦ i.2
            deg := fun i ↦ min i.1 b
            coord := σ
            e_mem := fun i ↦ ?_
            coord_mem := fun {m x} hx i ↦ Cdga.mem_ofComm_gr.2 ?_
            sum_coord := hσe }, fun i ↦ min_le_right _ _⟩
  · rcases le_or_gt i.1 b with h | h
    · rw [min_eq_left h]; exact i.2.2
    · rw [zero h i.2.2]; exact zero_mem _
  · rcases eq_or_ne i.1 m with rfl | hi
    · rcases le_or_gt i.1 b with h | h
      · exact .inl (by rw [min_eq_left h, sub_self])
      · exact .inr (by rw [zero h hx, map_zero]; rfl)
    · exact .inr (hσ m x hx i hi)

/-- If a dg module over an algebra in degree zero is a resolution of the image of `p`, then the
kernel of `p` is acyclic for the filtration with one step. -/
theorem exists_isAcyclicKernel [IsScalarTower k A W] [IsScalarTower k A M]
    (𝓦 : DGModule (Cdga.ofComm k A) W) {p : W →ₗ[A] M} (hd : ∀ x, p (𝓦.d x) = 0)
    (exact : ∀ m, ∀ x ∈ 𝓦.gr m, p x = 0 → 𝓦.d x = 0 → ∃ y ∈ 𝓦.gr (m - 1), p y = 0 ∧ 𝓦.d y = x) :
    ∃ 𝓝 : FilModule (Cdga.ofComm k A) W, IsAcyclicKernel 𝓦 p 𝓝 := by
  refine ⟨{ gr := fun m ↦ 𝓦.gr m ⊓ LinearMap.ker (p.restrictScalars k)
            fil := fun q ↦ if q = 0 then ⊤ else ⊥
            d := 𝓦.d
            sgn := sg 𝓦.gr 1
            gr_le := fun m x _ ↦ by simp
            fil_succ_le := fun q ↦ by simp
            smul_gr := fun {i j a x} ha hx ↦ ⟨𝓦.smul_mem ha hx.1, ?_⟩
            smul_fil := fun {i q a x} ha hx ↦ ?_
            smul_fil_succ := fun {i q a x} hi ha hx ↦ ?_
            d_gr := fun {m x} hx ↦ ⟨𝓦.d_mem hx.1, hd x⟩
            d_fil := fun {m q x} hx hx' ↦ ?_
            sgn_apply := fun {m x} hx ↦ by rw [sg_apply hx.1, one_mul]
            d_smul := fun ha _ ↦ 𝓦.d_smul ha _
            d_d := fun _ ↦ 𝓦.d_d _ }, rfl, Iff.rfl, ?_, ⟨1, by simp⟩⟩
  · have : p x = 0 := hx.2
    change p (a • x) = 0
    rw [map_smul, this, smul_zero]
  · split_ifs at hx ⊢ with h
    · trivial
    · rw [(Submodule.mem_bot k).1 hx, smul_zero]; exact zero_mem _
  · rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
    · exact absurd hi (lt_irrefl 0)
    · rw [zero_smul]; exact zero_mem _
  · split_ifs at hx' ⊢ with h
    · trivial
    · rw [(Submodule.mem_bot k).1 hx', map_zero]; exact zero_mem _
  · intro m q x hx hxq hdx
    by_cases hq : q = 0
    · subst hq
      obtain ⟨y, hy, py, dy⟩ := exact m x hx.1 hx.2 (by simpa using hdx)
      exact ⟨y, ⟨hy, py⟩, by simp, by rw [dy, sub_self]; exact zero_mem _⟩
    · have : x = 0 := by simpa [hq] using hxq
      subst this
      exact ⟨0, zero_mem _, zero_mem _, by simp⟩

omit [Module k M] in
/-- Let `ρ` be a linear map on a dg module in negative degrees over an algebra in degree zero which
vanishes in the degrees different from `-1`. If each cycle in the kernel of `ρ` is a boundary, then
each homogeneous cycle in the kernel of `ρ` is the boundary of a homogeneous element in the kernel
of `ρ`. -/
theorem DGModule.exists_homogeneous_primitive (𝓦 : DGModule (Cdga.ofComm k A) W)
    (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥) {ρ : W →ₗ[A] M} (hρ : ∀ i ≠ -1, ∀ x ∈ 𝓦.gr i, ρ x = 0)
    (exact : ∀ x, 𝓦.d x = 0 → ρ x = 0 → ∃ y, 𝓦.d y = x) (m : ℤ) (x : W) (hx : x ∈ 𝓦.gr m)
    (hρx : ρ x = 0) (hdx : 𝓦.d x = 0) : ∃ y ∈ 𝓦.gr (m - 1), ρ y = 0 ∧ 𝓦.d y = x := by
  rcases le_or_gt 0 m with hm | hm
  · rw [neg m hm, Submodule.mem_bot] at hx
    exact ⟨0, zero_mem _, map_zero _, by rw [hx, map_zero]⟩
  · obtain ⟨y, rfl⟩ := exact x hdx hρx
    have hy := degCut_mem (𝒳 := 𝓦.gr) (m - 1) y
    refine ⟨_, hy, hρ _ (by lia) _ hy, ?_⟩
    rw [map_degCut_eq (𝒴 := 𝓦.gr) (m := 1) (fun _ _ ↦ 𝓦.d_mem), sub_add_cancel, degCut_self hx]

/-- **Structures on a resolution.** Let `𝓦` be a dg module over `A` on a graded projective module in
negative degrees, and let `ρ` be a linear map to the derivations which vanishes in the degrees
different from `-1` and whose image is closed under the commutator. If the complex with the
augmentation `ρ` is exact, then there is an `L∞`-algebroid on `𝓦` whose unary bracket is the
differential and whose anchor is `ρ`. -/
theorem exists_lInfAlgebroid_of_exact [Algebra ℚ k] [IsScalarTower k A W] [Module.Projective A W]
    (𝓦 : DGModule (Cdga.ofComm k A) W) (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥)
    {ρ : W →ₗ[A] Derivation k A A} (hρ : ∀ i ≠ -1, ∀ x ∈ 𝓦.gr i, ρ x = 0)
    (closed : ∀ X ∈ LinearMap.range ρ, ∀ Y ∈ LinearMap.range ρ, ⁅X, Y⁆ ∈ LinearMap.range ρ)
    (hρd : ∀ x, ρ (𝓦.d x) = 0) (exact : ∀ x, 𝓦.d x = 0 → ρ x = 0 → ∃ y, 𝓦.d y = x) :
    ∃ s : LInfAlgebroid 𝓦.toGrModule, (∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x) ∧ s.anchor = ρ := by
  obtain ⟨𝓑, h𝓑⟩ := exists_dualBasis_of_projective 𝓦.toGrModule (b := -1)
    fun i hi ↦ neg i (by lia)
  have ker (x : W) : ρ.rangeRestrict x = 0 ↔ ρ x = 0 := Subtype.ext_iff
  obtain ⟨𝓝, h𝓝⟩ := exists_isAcyclicKernel 𝓦 (p := ρ.rangeRestrict) (fun x ↦ (ker _).2 (hρd x))
    fun m x hx px dx ↦ by
      obtain ⟨y, hy, ρy, dy⟩ := 𝓦.exists_homogeneous_primitive neg hρ exact m x hx ((ker x).1 px) dx
      exact ⟨y, hy, (ker y).2 ρy, dy⟩
  obtain ⟨s, hs, hsp⟩ := exists_transfer (Cdga.isFormAlgebra_ofComm k A).isNonneg 𝓑 ⟨-1, h𝓑⟩
    (LInfAlgebroid.ofDerivations _ closed) ρ.rangeRestrict
    (fun i x hx ↦ DGModule.mem_ofDerivations_gr.2 <| or_iff_not_imp_left.2 fun hi ↦
      (ker x).2 (hρ i hi x hx))
    ρ.surjective_rangeRestrict
    (fun x ↦ ((ker _).2 (hρd x)).trans (LInfAlgebroid.ofDerivations_q_ι _ closed _).symm) h𝓝
  refine ⟨s, hs, LinearMap.ext fun x ↦ Derivation.ext fun f ↦ ?_⟩
  rw [PreLInfAlgebroid.anchor_apply, hsp.map_Q, map_ι]
  exact LInfAlgebroid.ofDerivations_Q_ι _ closed f _

end Exact

/-! ### The sum of the terms of a complex -/

section Complex

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {P : ℕ → Type*}
  [∀ i, AddCommGroup (P i)] [∀ i, Module k (P i)] [∀ i, Module A (P i)]
  [∀ i, IsScalarTower k A (P i)]

variable (k P) in
/-- The elements of degree `n` of the sum of the modules `P i`, where `P i` has degree
`-(i + 1)`. -/
def complexGr (n : ℤ) : Submodule k (⨁ i, P i) where
  carrier := {x | ∀ i : ℕ, n ≠ -(i + 1) → x i = 0}
  add_mem' hx hy i h := by rw [DirectSum.add_apply, hx i h, hy i h, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r x hx i h := by rw [DirectSum.smul_apply, hx i h, smul_zero]

theorem lof_mem_complexGr (i : ℕ) (x : P i) : lof k ℕ P i x ∈ complexGr k P (-(i + 1)) :=
  fun j h ↦ of_eq_of_ne i j x fun e ↦ h (by rw [e])

/-- An element of degree `-(i + 1)` lies in the term `P i`. -/
theorem lof_apply_of_mem_complexGr {i : ℕ} {x : ⨁ i, P i} (hx : x ∈ complexGr k P (-(i + 1))) :
    lof k ℕ P i (x i) = x :=
  DFinsupp.ext fun j ↦ by
    rcases eq_or_ne j i with rfl | h
    · exact of_eq_same j _
    · exact (of_eq_of_ne i j _ h).trans (hx j fun e ↦ h (by lia)).symm

noncomputable instance : Decomposition (complexGr k P) :=
  .ofLinearMap _ (DirectSum.toModule k ℕ _ fun i ↦
    lof k ℤ (fun n ↦ complexGr k P n) (-(i + 1)) ∘ₗ
      (lof k ℕ P i).codRestrict (complexGr k P (-(i + 1))) (lof_mem_complexGr i))
    (DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, toModule_lof, coeLinearMap_lof, LinearMap.id_apply]
      rfl)
    (DirectSum.linearMap_ext k fun n ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, coeLinearMap_lof, LinearMap.id_apply]
      by_cases h : ∃ i : ℕ, n = -(i + 1)
      · obtain ⟨i, rfl⟩ := h
        have hx := lof_apply_of_mem_complexGr x.2
        conv_lhs => rw [← hx]
        rw [toModule_lof]
        exact congrArg (lof k ℤ (fun n ↦ complexGr k P n) (-(i + 1))) (Subtype.ext hx)
      · have hx : x = 0 := Subtype.ext (DFinsupp.ext fun i ↦ x.2 i fun e ↦ h ⟨i, e⟩)
        rw [hx, ZeroMemClass.coe_zero, map_zero, map_zero])

/-- The differential of the sum of the terms of a complex `⋯ → P 1 → P 0`. -/
noncomputable def complexD (d : ∀ i, P (i + 1) →ₗ[A] P i) : (⨁ i, P i) →ₗ[A] ⨁ i, P i where
  toFun x := DFinsupp.mapRange (fun i ↦ d i) (fun i ↦ map_zero (d i))
    (DFinsupp.comapDomain (· + 1) (add_left_injective 1) x)
  map_add' _ _ := DFinsupp.ext fun i ↦ map_add (d i) _ _
  map_smul' a _ := DFinsupp.ext fun i ↦ map_smul (d i) a _

omit [∀ i, Module k (P i)] [∀ i, IsScalarTower k A (P i)] [Algebra k A] [CommRing k] in
theorem complexD_apply (d : ∀ i, P (i + 1) →ₗ[A] P i) (x : ⨁ i, P i) (i : ℕ) :
    complexD d x i = d i (x (i + 1)) := rfl

/-- The sum of the terms of a complex `⋯ → P 1 → P 0` of modules over `A` as a dg module. The term
`P i` has degree `-(i + 1)`. -/
noncomputable def DGModule.ofComplex (d : ∀ i, P (i + 1) →ₗ[A] P i)
    (hd : ∀ i x, d i (d (i + 1) x) = 0) : DGModule (Cdga.ofComm k A) (⨁ i, P i) where
  gr := complexGr k P
  smul_mem {i j a x} ha hx := by
    rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
    · intro l h
      rw [zero_add] at h
      rw [DirectSum.smul_apply, hx l h, smul_zero]
    · rw [zero_smul]; exact zero_mem _
  d := (complexD d).restrictScalars k
  d_mem {n x} hx i hi := by
    change d i (x (i + 1)) = 0
    rw [hx (i + 1) (by push_cast; lia), map_zero]
  d_smul {i a} ha x := by
    rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
    · simp [Cdga.ofComm]
    · simp
  d_d x := DFinsupp.ext fun i ↦ hd i _

theorem DGModule.ofComplex_gr_eq_bot (d : ∀ i, P (i + 1) →ₗ[A] P i)
    (hd : ∀ i x, d i (d (i + 1) x) = 0) {i : ℤ} (hi : 0 ≤ i) :
    (DGModule.ofComplex (k := k) d hd).gr i = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hx ↦ DFinsupp.ext fun j ↦ hx j (by lia)

omit [∀ i, Module k (P i)] [∀ i, IsScalarTower k A (P i)] [Algebra k A] [CommRing k] in
/-- In the sum of the terms of an exact complex, each cycle in the kernel of the augmentation is a
boundary. -/
theorem exists_complexD_eq {M : Type*} [AddCommGroup M] [Module A M] {d : ∀ i, P (i + 1) →ₗ[A] P i}
    {ε : P 0 →ₗ[A] M} (exact₀ : Function.Exact (d 0) ε)
    (exact : ∀ i, Function.Exact (d (i + 1)) (d i)) {x : ⨁ i, P i} (hx : complexD d x = 0)
    (hx₀ : ε (x 0) = 0) : ∃ y, complexD d y = x := by
  classical
  have h : ∀ i, ∃ z, d i z = x i := fun i ↦ by
    cases i with
    | zero => exact (exact₀ _).1 hx₀
    | succ i => exact (exact i _).1 (DFunLike.congr_fun hx i)
  choose z hz using h
  have key (i : ℕ) (y : P (i + 1)) : complexD d (lof A ℕ P (i + 1) y) = lof A ℕ P i (d i y) :=
    DFinsupp.ext fun j ↦ by
      rw [complexD_apply]
      rcases eq_or_ne j i with rfl | h
      · rw [DirectSum.lof_apply, DirectSum.lof_apply]
      · exact (congrArg (d j) (of_eq_of_ne (i + 1) (j + 1) y (by lia))).trans
          ((map_zero (d j)).trans (of_eq_of_ne i j _ h).symm)
  refine ⟨∑ i ∈ DFinsupp.support x, lof A ℕ P (i + 1) (z i), ?_⟩
  rw [map_sum]
  exact (Finset.sum_congr rfl fun i _ ↦ (key i (z i)).trans (by rw [hz, lof_eq_of])).trans
    (DirectSum.sum_support_of x)

/-- **Structures on a projective resolution.** Let `⋯ → P 1 → P 0` be a complex of projective
modules over `A`, let `ε` be a linear map from `P 0` to the derivations whose image is closed under
the commutator, and let the complex with the augmentation `ε` be exact. Then the sum of the modules
`P i`, where `P i` has degree `-(i + 1)`, has the structure of an `L∞`-algebroid whose unary bracket
is the differential and whose anchor is `ε` on `P 0` and zero on the other terms. -/
theorem exists_lInfAlgebroid_ofComplex [Algebra ℚ k] [∀ i, Module.Projective A (P i)]
    {d : ∀ i, P (i + 1) →ₗ[A] P i} {ε : P 0 →ₗ[A] Derivation k A A}
    (closed : ∀ X ∈ LinearMap.range ε, ∀ Y ∈ LinearMap.range ε, ⁅X, Y⁆ ∈ LinearMap.range ε)
    (exact₀ : Function.Exact (d 0) ε) (exact : ∀ i, Function.Exact (d (i + 1)) (d i)) :
    ∃ s : LInfAlgebroid
        (DGModule.ofComplex (k := k) d fun i x ↦ (exact i _).2 ⟨x, rfl⟩).toGrModule,
      (∀ x, s.q (ι _ x) = complexD d x) ∧ ∀ x, s.anchor x = ε (x 0) := by
  have range : LinearMap.range (ε ∘ₗ DirectSum.component A ℕ P 0) = LinearMap.range ε :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 fun x ↦
      ⟨lof A ℕ P 0 x, component.lof_self A 0 x⟩)
  obtain ⟨s, hs, hs'⟩ := exists_lInfAlgebroid_of_exact (DGModule.ofComplex (k := k) d _)
    (fun i hi ↦ DGModule.ofComplex_gr_eq_bot d _ hi) (ρ := ε ∘ₗ DirectSum.component A ℕ P 0)
    (fun i hi x hx ↦ (congrArg ε (hx 0 (by simpa using hi))).trans (map_zero ε))
    (by rw [range]; exact closed) (fun x ↦ (exact₀ _).2 ⟨x 1, rfl⟩)
    fun x hx hx₀ ↦ exists_complexD_eq exact₀ exact hx hx₀
  exact ⟨s, hs, fun x ↦ by rw [hs']; rfl⟩

end Complex

/-! ### Geometric resolutions -/

namespace LInfAlgebroidCat

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- The `L∞`-algebroid `X` over `A` is a geometric resolution of the module `𝔣` of derivations: its
underlying module is graded projective and lies in negative degrees, and the complex
`⋯ → X ^ (-2) → X ^ (-1) → 𝔣 → 0`, whose augmentation is the anchor, is exact. -/
structure IsResolution (X : LInfAlgebroidCat (Cdga.ofComm k A))
    (𝔣 : Submodule A (Derivation k A A)) : Prop where
  projective : Module.Projective A X.carrier
  gr_eq_bot : ∀ i, 0 ≤ i → X.dg.gr i = ⊥
  range_anchor : LinearMap.range X.str.anchor = 𝔣
  exact : ∀ x, X.dg.d x = 0 → X.str.anchor x = 0 → ∃ y, X.dg.d y = x

/-- The homogeneous parts of `X` are finitely generated modules over `A`. -/
def IsDegreewiseFinite (X : LInfAlgebroidCat (Cdga.ofComm k A)) : Prop :=
  ∀ i, (X.dg.toGrModule.baseGr i).FG

/-- A closed module of derivations as an object of the category of `L∞`-algebroids over `A`. -/
noncomputable def ofDerivations (𝔣 : Submodule A (Derivation k A A))
    (h𝔣 : ∀ X ∈ 𝔣, ∀ Y ∈ 𝔣, ⁅X, Y⁆ ∈ 𝔣) : LInfAlgebroidCat (Cdga.ofComm k A) where
  carrier := 𝔣
  dg := DGModule.ofDerivations 𝔣
  str := LInfAlgebroid.ofDerivations 𝔣 h𝔣
  str_ι := LInfAlgebroid.ofDerivations_q_ι 𝔣 h𝔣

/-- The morphism from an `L∞`-algebroid over `A` to the algebroid of all derivations. Its Taylor
coefficients are the anchor and the higher anchors. -/
noncomputable def toDerivations (X : LInfAlgebroidCat (Cdga.ofComm k A)) :
    X ⟶ ofDerivations ⊤ fun _ _ _ _ ↦ Submodule.mem_top :=
  X.str.anchorHom _ fun _ ↦ Submodule.mem_top

/-- The algebroid of all derivations is a terminal object of the category of `L∞`-algebroids over
`A`. -/
noncomputable def isTerminalOfDerivations : Limits.IsTerminal
    (ofDerivations (⊤ : Submodule A (Derivation k A A)) fun _ _ _ _ ↦ Submodule.mem_top) :=
  .ofUniqueHom toDerivations fun _ _ ↦
    LInfHom.eq_of_injective_anchor (LInfAlgebroid.eq_zero_of_ofDerivations_Q _ _) _ _

variable {X Y : LInfAlgebroidCat (Cdga.ofComm k A)} {𝔣 : Submodule A (Derivation k A A)}

/-- **The maps to a module of derivations.** Let `X` be an `L∞`-algebroid on a module in negative
degrees whose anchor has values in `𝔣`. Then the space of all `L∞`-morphisms from `X` to `𝔣` is a
point: it has one simplex in each degree. This simplex is the anchor of `X`. -/
theorem nonempty_unique_simplex (neg : ∀ i, 0 ≤ i → X.dg.gr i = ⊥)
    (h𝔣 : ∀ X ∈ 𝔣, ∀ Y ∈ 𝔣, ⁅X, Y⁆ ∈ 𝔣) (hX : ∀ x, X.str.anchor x ∈ 𝔣) (a : SimplexCategoryᵒᵖ) :
    Nonempty (Unique ((mapSSet X.str_ι (ofDerivations 𝔣 h𝔣).str_ι).obj a)) :=
  nonempty_unique_mapSSet X.str_ι (LInfAlgebroid.ofDerivations_q_ι 𝔣 h𝔣)
    (LInfAlgebroid.eq_zero_of_ofDerivations_Q 𝔣 h𝔣)
    ((X.str.strictAnchor_of_neg neg).isStrictHom_anchor h𝔣 hX).toLInfHom a

namespace IsResolution

omit [CharZero k] in
theorem anchor_mem (h : X.IsResolution 𝔣) (x : X.carrier) : X.str.anchor x ∈ 𝔣 := by
  rw [← h.range_anchor]
  exact ⟨x, rfl⟩

omit [CharZero k] in
theorem strictAnchor (h : X.IsResolution 𝔣) : X.str.StrictAnchor :=
  X.str.strictAnchor_of_neg h.gr_eq_bot

omit [CharZero k] in
/-- A module of derivations with a geometric resolution is closed under the commutator. -/
theorem lie_mem (h : X.IsResolution 𝔣) : ∀ X ∈ 𝔣, ∀ Y ∈ 𝔣, ⁅X, Y⁆ ∈ 𝔣 := by
  rw [← h.range_anchor]
  exact h.strictAnchor.lie_mem_range_anchor

/-- **The universal property of a geometric resolution.** Let `Y` be a geometric resolution of `𝔣`,
and let `X` be an `L∞`-algebroid on a graded projective module in negative degrees whose anchor has
values in `𝔣`. Then the space of all `L∞`-morphisms from `X` to `Y` is a contractible Kan
complex. -/
theorem isContractibleKan_mapSSet (hY : Y.IsResolution 𝔣) [Module.Projective A X.carrier]
    (neg : ∀ i, 0 ≤ i → X.dg.gr i = ⊥) (hX : ∀ x, X.str.anchor x ∈ 𝔣) :
    IsContractibleKan (mapSSet X.str_ι Y.str_ι) := by
  obtain ⟨𝓑, h𝓑⟩ := exists_dualBasis_of_projective X.dg.toGrModule (b := -1)
    fun i hi ↦ neg i (by lia)
  have ker (x : Y.carrier) : Y.str.anchor.codRestrict 𝔣 hY.anchor_mem x = 0 ↔ Y.str.anchor x = 0 :=
    Subtype.ext_iff
  obtain ⟨𝓝, h𝓝⟩ := exists_isAcyclicKernel Y.dg (p := Y.str.anchor.codRestrict 𝔣 hY.anchor_mem)
    (fun x ↦ (ker _).2 (by rw [← Y.str_ι, hY.strictAnchor.anchor_q_ι]))
    fun m x hx px dx ↦ by
      obtain ⟨y, hy, ρy, dy⟩ := Y.dg.exists_homogeneous_primitive hY.gr_eq_bot
        (fun i hi x hx ↦ Y.str.anchor_eq_zero_of_ne hi hx) hY.exact m x hx ((ker x).1 px) dx
      exact ⟨y, hy, (ker y).2 ρy, dy⟩
  exact HolFol.isContractibleKan_mapSSet X.str_ι Y.str_ι
    (LInfAlgebroid.ofDerivations_q_ι 𝔣 hY.lie_mem)
    (LInfAlgebroid.eq_zero_of_ofDerivations_Q 𝔣 hY.lie_mem)
    ((X.str.strictAnchor_of_neg neg).isStrictHom_anchor hY.lie_mem hX)
    (hY.strictAnchor.isStrictHom_anchor hY.lie_mem hY.anchor_mem)
    (Cdga.isFormAlgebra_ofComm k A).isNonneg 𝓑 ⟨-1, h𝓑⟩
    (fun ⟨X, hX⟩ ↦ by
      rw [← hY.range_anchor] at hX
      obtain ⟨x, hx⟩ := hX
      exact ⟨x, Subtype.ext hx⟩) h𝓝

/-- There is an `L∞`-morphism to a geometric resolution of `𝔣` from each `L∞`-algebroid on a graded
projective module in negative degrees whose anchor has values in `𝔣`. -/
theorem nonempty_hom (hY : Y.IsResolution 𝔣) [Module.Projective A X.carrier]
    (neg : ∀ i, 0 ≤ i → X.dg.gr i = ⊥) (hX : ∀ x, X.str.anchor x ∈ 𝔣) : Nonempty (X ⟶ Y) :=
  (hY.isContractibleKan_mapSSet neg hX).nonempty.map (SimplicialCategory.homEquiv' X Y).symm

/-- The augmentation of a geometric resolution: the anchor, a strict morphism to `𝔣`. -/
noncomputable def augmentation (h : X.IsResolution 𝔣) : X ⟶ ofDerivations 𝔣 h.lie_mem :=
  (h.strictAnchor.isStrictHom_anchor h.lie_mem h.anchor_mem).toLInfHom

/-- **The simplices of the mapping spaces commute with the augmentations.** The composition of a
family `f` of simplices of the mapping space from `X` to `Y` with the augmentation of `Y` is
constant, with the augmentation of `X` as value. -/
theorem comp_augmentation (hX : X.IsResolution 𝔣) (hY : Y.IsResolution 𝔣) {K : SSet.{u}}
    (f : K ⟶ SimplicialCategory.sHom X Y) :
    f ≫ eHomWhiskerLeft SSet.{u} X hY.augmentation =
      SSet.const (SimplicialCategory.homEquiv' X _ hX.augmentation) :=
  SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    obtain ⟨h⟩ := nonempty_unique_simplex hX.gr_eq_bot hY.lie_mem hX.anchor_mem a
    exact h.instSubsingleton.elim _ _

end IsResolution

/-- **Existence of geometric resolutions.** Let `𝔣` be a module of derivations which is closed under
the commutator. Each projective resolution `⋯ → P 1 → P 0 → 𝔣` of the `A`-module `𝔣` underlies a
geometric resolution, whose anchor is the augmentation `ε` on `P 0` and zero on the other terms. -/
theorem exists_isResolution_ofComplex {P : ℕ → Type u} [∀ i, AddCommGroup (P i)]
    [∀ i, Module k (P i)] [∀ i, Module A (P i)] [∀ i, IsScalarTower k A (P i)]
    [∀ i, Module.Projective A (P i)] {d : ∀ i, P (i + 1) →ₗ[A] P i} {ε : P 0 →ₗ[A] Derivation k A A}
    (hε : LinearMap.range ε = 𝔣) (closed : ∀ X ∈ 𝔣, ∀ Y ∈ 𝔣, ⁅X, Y⁆ ∈ 𝔣)
    (exact₀ : Function.Exact (d 0) ε) (exact : ∀ i, Function.Exact (d (i + 1)) (d i)) :
    ∃ s : LInfAlgebroid
        (DGModule.ofComplex (k := k) d fun i x ↦ (exact i _).2 ⟨x, rfl⟩).toGrModule,
      ∃ hs : ∀ x, s.q (ι _ x) = complexD d x, (∀ x, s.anchor x = ε (x 0)) ∧
        IsResolution ⟨⨁ i, P i, DGModule.ofComplex d _, s, hs⟩ 𝔣 := by
  obtain ⟨s, hs, hs'⟩ := exists_lInfAlgebroid_ofComplex (k := k) (hε ▸ closed) exact₀ exact
  refine ⟨s, hs, hs', inferInstance,
    fun i hi ↦ DGModule.ofComplex_gr_eq_bot d (fun i x ↦ (exact i _).2 ⟨x, rfl⟩) hi, ?_,
    fun x hx hx₀ ↦ exists_complexD_eq exact₀ exact hx ((hs' x).symm.trans hx₀)⟩
  rw [← hε]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨x 0, (hs' x).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨lof A ℕ P 0 x, (hs' _).trans (congrArg ε (DirectSum.lof_apply A 0 x))⟩

omit [CharZero k] in
/-- The sum of the terms of a complex of finitely generated modules is degreewise finite. -/
theorem isDegreewiseFinite_ofComplex {P : ℕ → Type u} [∀ i, AddCommGroup (P i)]
    [∀ i, Module k (P i)] [∀ i, Module A (P i)] [∀ i, IsScalarTower k A (P i)]
    [∀ i, Module.Finite A (P i)] {d : ∀ i, P (i + 1) →ₗ[A] P i}
    (hd : ∀ i x, d i (d (i + 1) x) = 0) (s : LInfAlgebroid (DGModule.ofComplex d hd).toGrModule)
    (hs : ∀ x, s.q (ι _ x) = complexD d x) :
    IsDegreewiseFinite (k := k) ⟨⨁ i, P i, DGModule.ofComplex d hd, s, hs⟩ := by
  intro n
  by_cases h : ∃ i : ℕ, n = -(i + 1)
  · obtain ⟨i, rfl⟩ := h
    have : (DGModule.ofComplex (k := k) d hd).toGrModule.baseGr (-(i + 1)) =
        LinearMap.range (lof A ℕ P i) := le_antisymm
      (fun x hx ↦ ⟨x i, lof_apply_of_mem_complexGr hx⟩)
      (by rintro _ ⟨x, rfl⟩; exact lof_mem_complexGr (k := k) i x)
    rw [this]
    exact Submodule.fg_range _
  · have : (DGModule.ofComplex (k := k) d hd).toGrModule.baseGr n = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun x hx ↦ DFinsupp.ext fun i ↦ hx i fun e ↦ h ⟨i, e⟩
    rw [this]
    exact Submodule.fg_bot

open scoped ModuleCat in
/-- Each module of derivations which is closed under the commutator has a geometric resolution. -/
theorem exists_isResolution (closed : ∀ X ∈ 𝔣, ∀ Y ∈ 𝔣, ⁅X, Y⁆ ∈ 𝔣) :
    ∃ X : LInfAlgebroidCat (Cdga.ofComm k A), X.IsResolution 𝔣 := by
  let P := projectiveResolution (ModuleCat.of A 𝔣)
  let π : P.complex.X 0 →ₗ[A] 𝔣 := (P.π.f 0).hom
  have hπ : Function.Surjective π := (ModuleCat.epi_iff_surjective (P.π.f 0)).1 inferInstance
  have exact₀ : Function.Exact (P.complex.d 1 0).hom π :=
    LinearMap.exact_iff.2 ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 P.exact₀).symm
  obtain ⟨s, hs, -, h⟩ := exists_isResolution_ofComplex (k := k) (𝔣 := 𝔣)
    (P := fun i ↦ P.complex.X i) (d := fun i ↦ (P.complex.d (i + 1) i).hom) (ε := 𝔣.subtype ∘ₗ π)
    (by rw [LinearMap.range_comp, LinearMap.range_eq_top.2 hπ, Submodule.map_top,
      Submodule.range_subtype]) closed
    (fun x ↦ (map_eq_zero_iff _ 𝔣.injective_subtype).trans (exact₀ x))
    fun i ↦ LinearMap.exact_iff.2
      ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 (P.exact_succ i)).symm
  exact ⟨_, h⟩

end LInfAlgebroidCat

end HolFol
