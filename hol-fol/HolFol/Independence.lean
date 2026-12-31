module

public import HolFol.Classical
public import HolFol.Comparison
public import HolFol.Contractible
public import HolFol.StrictFiber

/-!
# Transfer and independence for a dg Lie algebroid

The theorems on comparisons and on contractibility are formulated for an adapted resolution of an
`L∞`-algebroid, in the shifted convention. Here we state them for an adapted resolution `p : 𝓔 → 𝓛`
of a dg Lie algebroid, as in the paper. The theorem on the existence of comparisons holds for any
`L∞`-algebroid on `𝓛[1]`.

* `HolFol.DGLieAlgebroid.IsShift` says that an `L∞`-algebroid on `𝓛[1]` is the one given by the
  structure of a dg Lie algebroid on `𝓛`. It exists and it is unique.
* `HolFol.exists_adapted_transfer_strict` is the algebraic form of Theorem `thm:adapted-transfer`:
  there is an `L∞`-algebroid on `𝓔[1]` with the given differential for which `p[1]` is a strict
  morphism.
* `HolFol.DGLieAlgebroid.IsShift.isStrictHom`: a morphism of dg Lie algebroids is a strict morphism
  of these `L∞`-algebroids. This is a case of `HolFol.DGLieAlgebroid.IsShift.isStrictHomOver`, where
  the two algebroids may be over different dg algebras (`HolFol.IsStrictHomOver`).
* `HolFol.DGLieAlgebroid.IsShift.isStrictHom_of_injective_anchor` is Remark `rem:strict-fiber`: if
  the anchor of `𝓛` is injective, then the strictness of `p[1]` is automatic.
* `HolFol.isContractibleKan_adapted_structures`, `HolFol.isContractibleKan_adapted_comparisons` and
  `HolFol.exists_adapted_comparison` are the algebraic form of Theorem `thm:adapted-independence`.

Continuity and locality of the brackets are not part of these statements.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

section Semilinear

variable {k A A' : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
variable {𝓐 : Cdga k A} {𝓐' : Cdga k A'}

section Definitions

variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W]
variable {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A' W']

/-- The map `j` has degree zero and is linear over the homomorphism `φ`. -/
structure IsSemilinear (φ : CdgaHom 𝓐 𝓐') (𝓦 : GrModule 𝓐 W) (𝓦' : GrModule 𝓐' W')
    (j : W →ₗ[k] W') : Prop where
  map_mem : ∀ i, ∀ x ∈ 𝓦.gr i, j x ∈ 𝓦'.gr i
  map_smul : ∀ a x, j (a • x) = φ.toAlgHom a • j x

/-- The map `g` is a strict morphism over `φ` from the `L∞`-algebroid `s` over `𝓐` to the
`L∞`-algebroid `t` over `𝓐'`: it commutes with the brackets and with the anchors. -/
structure IsStrictHomOver (φ : CdgaHom 𝓐 𝓐') {𝓦 : GrModule 𝓐 W} {𝓦' : GrModule 𝓐' W'}
    (s : PreLInfAlgebroid 𝓦) (t : PreLInfAlgebroid 𝓦') (g : W →ₗ[k] W') : Prop
    extends IsSemilinear φ 𝓦 𝓦' g where
  map_q : ∀ c, g (s.q c) = t.q (GSym.map g map_mem c)
  map_Q : ∀ a c, φ.toAlgHom (s.Q a c) = t.Q (φ.toAlgHom a) (GSym.map g map_mem c)

end Definitions

variable {φ : CdgaHom 𝓐 𝓐'}
variable {E : Type*} [AddCommGroup E] [Module k E] [Module A E] [IsScalarTower k A E]
variable {E' : Type*} [AddCommGroup E'] [Module k E'] [Module A' E'] [IsScalarTower k A' E']

variable (𝓐 𝓐') in
/-- The map `s x ↦ s (j x)` of the shifted modules. -/
noncomputable def shiftLin (j : E →ₗ[k] E') : Shift 𝓐 E →ₗ[k] Shift 𝓐' E' :=
  (shift 𝓐' E').toLinearMap ∘ₗ j ∘ₗ (shift 𝓐 E).symm.toLinearMap

omit [Module A E] [IsScalarTower k A E] [Module A' E'] [IsScalarTower k A' E'] in
theorem shiftLin_shift (j : E →ₗ[k] E') (x : E) :
    shiftLin 𝓐 𝓐' j (shift 𝓐 E x) = shift 𝓐' E' (j x) := rfl

omit [IsScalarTower k A E] [IsScalarTower k A' E'] in
/-- If `j` commutes with the differentials, then so does its shift. -/
theorem shiftLin_d {𝓔 : DGModule 𝓐 E} {𝓔' : DGModule 𝓐' E'} {j : E →ₗ[k] E'}
    (hj : ∀ x, j (𝓔.d x) = 𝓔'.d (j x)) (x : Shift 𝓐 E) :
    shiftLin 𝓐 𝓐' j (𝓔.shift.d x) = 𝓔'.shift.d (shiftLin 𝓐 𝓐' j x) := by
  obtain ⟨x, rfl⟩ := (shift 𝓐 E).surjective x
  change shift 𝓐' E' (j (-𝓔.d x)) = -shift 𝓐' E' (𝓔'.d (j x))
  rw [map_neg, map_neg, hj]

/-- A homomorphism of dg algebras commutes with the signs. -/
theorem CdgaHom.map_sg (φ : CdgaHom 𝓐 𝓐') (m : ℤ) (a : A) :
    φ.toAlgHom (sg 𝓐.gr m a) = sg 𝓐'.gr m (φ.toAlgHom a) :=
  LinearMap.congr_fun (f := φ.toAlgHom.toLinearMap ∘ₗ sg 𝓐.gr m)
    (g := sg 𝓐'.gr m ∘ₗ φ.toAlgHom.toLinearMap) (hom_ext_of_mem (𝒲 := 𝓐.gr) fun i a ha ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      rw [sg_apply ha, sg_apply (φ.map_mem ha), ← AlgHom.toLinearMap_apply, map_units_smul,
        AlgHom.toLinearMap_apply]) a

omit [IsScalarTower k A E] [IsScalarTower k A' E'] in
theorem IsSemilinear.shift {𝓔 : DGModule 𝓐 E} {𝓔' : DGModule 𝓐' E'} {j : E →ₗ[k] E'}
    (hj : IsSemilinear φ 𝓔.toGrModule 𝓔'.toGrModule j) :
    IsSemilinear φ 𝓔.shift.toGrModule 𝓔'.shift.toGrModule (shiftLin 𝓐 𝓐' j) where
  map_mem i x hx := by
    obtain ⟨x, rfl⟩ := (HolFol.shift 𝓐 E).surjective x
    exact 𝓔'.shift_mem.2 (hj.map_mem _ _ (𝓔.shift_mem.1 hx))
  map_smul a x := by
    obtain ⟨x, rfl⟩ := (HolFol.shift 𝓐 E).surjective x
    rw [smul_shift, shiftLin_shift, shiftLin_shift, hj.map_smul, smul_shift, φ.map_sg]

end Semilinear

section Shift

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {L : Type*} [AddCommGroup L] [Module k L] [Module A L] [IsScalarTower k A L]

/-- The `L∞`-algebroid `ℓ` on `𝓛[1]` is the one given by the dg Lie algebroid `𝓛`. Its unary bracket
is `s x ↦ - s (d x)`, its binary bracket is `s x, s y ↦ (-1) ^ |x| s [x, y]`, its anchor is
`s x ↦ (-1) ^ (|a| (|x| - 1)) ρ x a`, and it has no other brackets or anchors. -/
structure DGLieAlgebroid.IsShift {𝓛 : DGModule 𝓐 L} (Λ : DGLieAlgebroid 𝓛)
    (ℓ : LInfAlgebroid 𝓛.shift.toGrModule) : Prop where
  q_ι : ∀ x, ℓ.q (ι 𝓛.shift.gr (shift 𝓐 L x)) = -shift 𝓐 L (𝓛.d x)
  q_ι_mul_ι : ∀ i, ∀ x ∈ 𝓛.gr i, ∀ y,
    ℓ.q (ι 𝓛.shift.gr (shift 𝓐 L x) * ι 𝓛.shift.gr (shift 𝓐 L y)) =
      i.negOnePow • shift 𝓐 L (Λ.bracket x y)
  q_eq_zero : ∀ n ≥ 3, ∀ c ∈ ar 𝓛.shift.gr n, ℓ.q c = 0
  Q_ι : ∀ i j, ∀ x ∈ 𝓛.gr i, ∀ a ∈ 𝓐.gr j,
    ℓ.Q a (ι 𝓛.shift.gr (shift 𝓐 L x)) = (j * (i - 1)).negOnePow • Λ.anchor x a
  strictAnchor : ℓ.StrictAnchor

section Semilinear

variable {A' : Type*} [Ring A'] [Algebra k A'] {𝓐' : Cdga k A'} {φ : CdgaHom 𝓐 𝓐'}
variable {L' : Type*} [AddCommGroup L'] [Module k L'] [Module A' L'] [IsScalarTower k A' L']

omit [IsScalarTower k A L] [IsScalarTower k A' L'] in
/-- The bracket of words is compatible with a morphism of dg Lie algebroids over `φ`. -/
theorem DGLieAlgebroid.IsShift.map_q_of_semilinear {𝓛 : DGModule 𝓐 L} {𝓛' : DGModule 𝓐' L'}
    {Λ : DGLieAlgebroid 𝓛} {Λ' : DGLieAlgebroid 𝓛'} {ℓ : LInfAlgebroid 𝓛.shift.toGrModule}
    {ℓ' : LInfAlgebroid 𝓛'.shift.toGrModule} (hℓ : Λ.IsShift ℓ) (hℓ' : Λ'.IsShift ℓ')
    {g : L →ₗ[k] L'} (hg : IsSemilinear φ 𝓛.toGrModule 𝓛'.toGrModule g)
    (hd : ∀ x, g (𝓛.d x) = 𝓛'.d (g x))
    (hb : ∀ x y, g (Λ.bracket x y) = Λ'.bracket (g x) (g y)) (c : GSym 𝓛.shift.gr) :
    shiftLin 𝓐 𝓐' g (ℓ.q c) = ℓ'.q (GSym.map (shiftLin 𝓐 𝓐' g) hg.shift.map_mem c) := by
  refine LinearMap.congr_fun (f := shiftLin 𝓐 𝓐' g ∘ₗ ℓ.q)
    (g := ℓ'.q ∘ₗ (GSym.map (shiftLin 𝓐 𝓐' g) hg.shift.map_mem).toLinearMap)
    (hom_ext_ar fun n c hc ↦ ?_) c
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  by_cases hn : 3 ≤ n
  · rw [hℓ.q_eq_zero n hn c hc, hℓ'.q_eq_zero n hn _ (map_mem_wt _ hg.shift.map_mem _ hc), map_zero]
  induction hc using Submodule.span_induction with
  | zero => simp only [map_zero]
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | smul r a _ ha => simp only [map_smul, ha]
  | mem c h =>
    obtain ⟨l, hl, hl₁⟩ := h
    cases hl with
    | one => rw [ℓ.q_one, map_one, ℓ'.q_one, map_zero]
    | @cons i x hx _ _ hc =>
      obtain ⟨x, rfl⟩ := (shift 𝓐 L).surjective x
      cases hc with
      | one =>
        rw [mul_one, GSym.map_ι, shiftLin_shift, hℓ.q_ι, hℓ'.q_ι, map_neg, shiftLin_shift, hd]
      | @cons j y hy _ _ hc =>
        obtain ⟨y, rfl⟩ := (shift 𝓐 L).surjective y
        have hx := 𝓛.shift_mem.1 hx
        cases hc with
        | one =>
          rw [mul_one, map_mul (GSym.map _ hg.shift.map_mem), GSym.map_ι, GSym.map_ι,
            shiftLin_shift, shiftLin_shift, hℓ.q_ι_mul_ι _ x hx,
            hℓ'.q_ι_mul_ι _ _ (hg.map_mem _ x hx), map_units_smul, shiftLin_shift, hb]
        | cons _ _ => simp at hl₁; omega

omit [IsScalarTower k A L] [IsScalarTower k A' L'] in
/-- The anchor of words is compatible with a morphism of dg Lie algebroids over `φ`. -/
theorem DGLieAlgebroid.IsShift.map_Q_of_semilinear {𝓛 : DGModule 𝓐 L} {𝓛' : DGModule 𝓐' L'}
    {Λ : DGLieAlgebroid 𝓛} {Λ' : DGLieAlgebroid 𝓛'} {ℓ : LInfAlgebroid 𝓛.shift.toGrModule}
    {ℓ' : LInfAlgebroid 𝓛'.shift.toGrModule} (hℓ : Λ.IsShift ℓ) (hℓ' : Λ'.IsShift ℓ')
    {g : L →ₗ[k] L'} (hg : IsSemilinear φ 𝓛.toGrModule 𝓛'.toGrModule g)
    (ha : ∀ x a, φ.toAlgHom (Λ.anchor x a) = Λ'.anchor (g x) (φ.toAlgHom a))
    (a : A) (c : GSym 𝓛.shift.gr) :
    φ.toAlgHom (ℓ.Q a c) =
      ℓ'.Q (φ.toAlgHom a) (GSym.map (shiftLin 𝓐 𝓐' g) hg.shift.map_mem c) := by
  rw [hℓ.strictAnchor.Q_apply, hℓ'.strictAnchor.Q_apply, counit_map, letter_map, map_add, map_smul,
    φ.map_d]
  generalize letter 𝓛.shift.gr c = x
  obtain ⟨x, rfl⟩ := (shift 𝓐 L).surjective x
  congr 1
  induction x using Decomposition.inductionOn 𝓛.gr with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous i x =>
    induction a using Decomposition.inductionOn 𝓐.gr with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | @homogeneous j a =>
      rw [hℓ.Q_ι i j x x.2 a a.2, shiftLin_shift,
        hℓ'.Q_ι i j _ (hg.map_mem i _ x.2) _ (φ.map_mem a.2), ← ha]
      exact map_units_smul φ.toAlgHom.toLinearMap _ _

omit [IsScalarTower k A L] [IsScalarTower k A' L'] in
/-- **Morphisms of dg Lie algebroids over `φ`.** Let `g : 𝓛 → 𝓛'` be a linear map of degree zero
over `φ` which commutes with the differentials, the brackets and the anchors of two dg Lie
algebroids. Then `g[1]` is a strict morphism over `φ` of the corresponding `L∞`-algebroids. -/
theorem DGLieAlgebroid.IsShift.isStrictHomOver {𝓛 : DGModule 𝓐 L} {𝓛' : DGModule 𝓐' L'}
    {Λ : DGLieAlgebroid 𝓛} {Λ' : DGLieAlgebroid 𝓛'} {ℓ : LInfAlgebroid 𝓛.shift.toGrModule}
    {ℓ' : LInfAlgebroid 𝓛'.shift.toGrModule} (hℓ : Λ.IsShift ℓ) (hℓ' : Λ'.IsShift ℓ')
    {g : L →ₗ[k] L'} (hg : IsSemilinear φ 𝓛.toGrModule 𝓛'.toGrModule g)
    (hd : ∀ x, g (𝓛.d x) = 𝓛'.d (g x))
    (hb : ∀ x y, g (Λ.bracket x y) = Λ'.bracket (g x) (g y))
    (ha : ∀ x a, φ.toAlgHom (Λ.anchor x a) = Λ'.anchor (g x) (φ.toAlgHom a)) :
    IsStrictHomOver φ ℓ.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid (shiftLin 𝓐 𝓐' g) :=
  ⟨hg.shift, hℓ.map_q_of_semilinear hℓ' hg hd hb, hℓ.map_Q_of_semilinear hℓ' hg ha⟩

end Semilinear

namespace DGLieAlgebroid

variable {𝓛 : DGModule 𝓐 L} {Λ : DGLieAlgebroid 𝓛} {ℓ : LInfAlgebroid 𝓛.shift.toGrModule}

/-- A dg Lie algebroid has a corresponding `L∞`-algebroid. -/
theorem exists_isShift (Λ : DGLieAlgebroid 𝓛) :
    ∃ ℓ : LInfAlgebroid 𝓛.shift.toGrModule, Λ.IsShift ℓ :=
  let ⟨ℓ, h₁, h₂, h₃, h₄, h₅⟩ := Λ.exists_toLInf
  ⟨ℓ, h₁, h₂, h₃, h₄, h₅⟩

omit [IsScalarTower k A L] in
/-- The unary bracket of the corresponding `L∞`-algebroid is the differential of `𝓛[1]`. -/
theorem IsShift.q_eq_d (hℓ : Λ.IsShift ℓ) (x : Shift 𝓐 L) : ℓ.q (ι 𝓛.shift.gr x) = 𝓛.shift.d x := by
  obtain ⟨x, rfl⟩ := (shift 𝓐 L).surjective x
  exact hℓ.q_ι x

/-- **A morphism of dg Lie algebroids is a strict morphism.** Let `p : 𝓔 → 𝓛` be a linear map of
degree zero over `𝓐` which commutes with the differentials and with the brackets of two dg Lie
algebroids, and let the anchor of `𝓔` be the anchor of `𝓛` composed with `p`. Then `p[1]` is a
strict morphism of the corresponding `L∞`-algebroids. -/
theorem IsShift.isStrictHom {E : Type*} [AddCommGroup E] [Module k E] [Module A E]
    [IsScalarTower k A E] {𝓔 : DGModule 𝓐 E} {Λ' : DGLieAlgebroid 𝓔}
    {s : LInfAlgebroid 𝓔.shift.toGrModule} (hs : Λ'.IsShift s) (hℓ : Λ.IsShift ℓ) {p : E →ₗ[A] L}
    (hp : ∀ i, ∀ x ∈ 𝓔.gr i, p x ∈ 𝓛.gr i) (hd : ∀ x, p (𝓔.d x) = 𝓛.d (p x))
    (hb : ∀ i, ∀ x ∈ 𝓔.gr i, ∀ y, p (Λ'.bracket x y) = Λ.bracket (p x) (p y))
    (ha : ∀ x a, Λ'.anchor x a = Λ.anchor (p x) a) :
    IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid (shiftHom 𝓐 p) :=
  have hb' (x y) : p (Λ'.bracket x y) = Λ.bracket (p x) (p y) := by
    induction x using Decomposition.inductionOn 𝓔.gr with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add x x' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | homogeneous x => exact hb _ x x.2 y
  have h := hs.isStrictHomOver (φ := .id 𝓐) (g := p.restrictScalars k) hℓ
    ⟨hp, fun a x ↦ p.map_smul a x⟩ hd hb' ha
  ⟨h.map_mem, h.map_q, h.map_Q⟩

/-- The `L∞`-algebroid of a dg Lie algebroid is unique. -/
theorem IsShift.unique {ℓ' : LInfAlgebroid 𝓛.shift.toGrModule} (hℓ : Λ.IsShift ℓ)
    (hℓ' : Λ.IsShift ℓ') : ℓ = ℓ' := by
  have h := hℓ.isStrictHom hℓ' (p := .id) (fun _ _ h ↦ h) (fun _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    fun _ _ ↦ rfl
  have hid (c) : GSym.map _ h.map_mem c = c := by
    induction c using GSym.induction with
    | one => exact map_one _
    | add c c' hc hc' => rw [map_add, hc, hc']
    | smul r c hc => rw [map_smul, hc]
    | mul i x _ c hc => rw [map_mul, hc, map_ι]; rfl
  exact LInfAlgebroid.eq_of_q_of_Q
    (LinearMap.ext fun c ↦ (h.map_q c).trans (congr_arg ℓ'.q (hid c)))
    (LinearMap.ext₂ fun a c ↦ (h.map_Q a c).trans (congr_arg (ℓ'.Q a) (hid c)))

omit [IsScalarTower k A L] in
/-- If the anchor of `𝓛` is injective, then so is the anchor of the corresponding
`L∞`-algebroid. -/
theorem IsShift.eq_zero_of_Q_eq_zero (hℓ : Λ.IsShift ℓ) (hinj : Function.Injective Λ.anchor)
    (y : Shift 𝓐 L) (hy : ∀ a, ℓ.Q a (ι 𝓛.shift.gr y) = 0) : y = 0 := by
  obtain ⟨y, rfl⟩ := (shift 𝓐 L).surjective y
  have key (i : ℤ) : (decompose 𝓛.gr y i : L) = 0 := by
    refine hinj (LinearMap.ext fun a ↦ ?_)
    rw [map_zero, LinearMap.zero_apply]
    induction a using Decomposition.inductionOn 𝓐.gr with
    | zero => rw [map_zero]
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
    | @homogeneous j a =>
      have h (y : L) : (decompose 𝓐.gr (ℓ.Q a (ι 𝓛.shift.gr (shift 𝓐 L y))) (i + j) : A) =
          (j * (i - 1)).negOnePow • Λ.anchor (decompose 𝓛.gr y i) a := by
        induction y using Decomposition.inductionOn 𝓛.gr with
        | zero => simp
        | add x y hx hy =>
          simp only [map_add, decompose_add, DirectSum.add_apply, Submodule.coe_add, hx, hy,
            LinearMap.add_apply, smul_add]
        | @homogeneous l y =>
          rw [hℓ.Q_ι l j y y.2 a a.2]
          have hm : (j * (l - 1)).negOnePow • Λ.anchor y a ∈ 𝓐.gr (l + j) :=
            units_smul_mem _ _ (Λ.anchor_mem y.2 a.2)
          by_cases hl : l = i
          · subst hl
            rw [decompose_of_mem_same _ hm, decompose_of_mem_same _ y.2]
          · rw [decompose_of_mem_ne _ hm (by omega), decompose_of_mem_ne _ y.2 hl, map_zero,
              LinearMap.zero_apply, smul_zero]
      have h₀ := h y
      rw [hy a, decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero] at h₀
      exact (smul_eq_zero_iff_eq _).1 h₀.symm
  classical
  rw [← sum_support_decompose 𝓛.gr y, Finset.sum_eq_zero fun i _ ↦ key i, map_zero]

variable {E : Type*} [AddCommGroup E] [Module k E] [Module A E] [IsScalarTower k A E]

/-- **Strictness is automatic over an injectively anchored target** (Remark `rem:strict-fiber`). Let
`p : 𝓔 → 𝓛` be a map of degree zero to a dg Lie algebroid with injective anchor. If an
`L∞`-algebroid on `𝓔[1]` has no higher anchors and its anchor is the one of `𝓛` composed with `p`,
then `p[1]` is a strict morphism. -/
theorem IsShift.isStrictHom_of_injective_anchor (hℓ : Λ.IsShift ℓ)
    (hinj : Function.Injective Λ.anchor) {𝓔 : DGModule 𝓐 E} {s : LInfAlgebroid 𝓔.shift.toGrModule}
    (hs : s.StrictAnchor) {p : E →ₗ[A] L} (hp : ∀ i, ∀ x ∈ 𝓔.gr i, p x ∈ 𝓛.gr i)
    (hQ : ∀ i j, ∀ x ∈ 𝓔.gr i, ∀ a ∈ 𝓐.gr j,
      s.Q a (ι 𝓔.shift.gr (shift 𝓐 E x)) = (j * (i - 1)).negOnePow • Λ.anchor (p x) a) :
    IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid (shiftHom 𝓐 p) := by
  refine .of_injective_anchor hs hℓ.strictAnchor (fun i x hx ↦ ?_) (fun a x ↦ ?_)
    (hℓ.eq_zero_of_Q_eq_zero hinj)
  · obtain ⟨x, rfl⟩ := (shift 𝓐 E).surjective x
    exact 𝓛.shift_mem.2 (hp _ _ (𝓔.shift_mem.1 hx))
  · obtain ⟨x, rfl⟩ := (shift 𝓐 E).surjective x
    change _ = ℓ.Q a (ι 𝓛.shift.gr (shift 𝓐 L (p x)))
    induction a using Decomposition.inductionOn 𝓐.gr with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb]
    | @homogeneous j a =>
      induction x using Decomposition.inductionOn 𝓔.gr with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | @homogeneous i x => rw [hQ i j x x.2 a a.2, hℓ.Q_ι i j _ (hp i x x.2) a a.2]

end DGLieAlgebroid

end Shift

section Transfer

variable {k A E L A₀ V L₀ : Type*} [CommRing k] [Algebra ℚ k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable [AddCommGroup E] [Module k E] [Module A E] [IsScalarTower k A E]
variable [AddCommGroup L] [Module k L] [Module A L] [IsScalarTower k A L]
variable [CommRing A₀] [Algebra k A₀] [Algebra A₀ A] [IsScalarTower k A₀ A]
variable [Module A₀ E] [IsScalarTower A₀ A E] [Module A₀ L] [IsScalarTower A₀ A L]
variable [AddCommGroup V] [Module A₀ V] [AddCommGroup L₀] [Module A₀ L₀]

/-- **Adapted kernel transfer** (the algebraic form of Theorem `thm:adapted-transfer`). Let
`p : 𝓔 → 𝓛` be an adapted resolution of length `r` of a dg Lie algebroid, and let `ℓ` be the
`L∞`-algebroid on `𝓛[1]` given by `𝓛`. Then there is an `L∞`-algebroid on `𝓔[1]` whose unary bracket
is the given differential, without higher anchors, without brackets of more than `r + 2` inputs, and
such that `p[1]` is a strict morphism to `ℓ`. The map `p` is a quasi-isomorphism by
`AdaptedResolution.isQuasiIso`. The same result in terms of the components is
`exists_adapted_transfer`. -/
theorem exists_adapted_transfer_strict (h : 𝓐.IsFormAlgebra A₀) {𝓔 : DGModule 𝓐 E}
    {𝓛 : DGModule 𝓐 L} {Λ : DGLieAlgebroid 𝓛} {ℓ : LInfAlgebroid 𝓛.shift.toGrModule}
    (hℓ : Λ.IsShift ℓ) (R : AdaptedResolution A₀ V L₀ 0 𝓔 𝓛) :
    ∃ s : LInfAlgebroid 𝓔.shift.toGrModule, (∀ x, s.q (ι 𝓔.shift.gr x) = 𝓔.shift.d x) ∧
      s.StrictAnchor ∧ (∀ n > R.r + 2, ∀ c ∈ ar 𝓔.shift.gr n, s.q c = 0) ∧
      IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid (shiftHom 𝓐 R.p) := by
  let _ := shiftModule 𝓐 A₀ E
  let _ := shiftModule 𝓐 A₀ L
  have _ := isScalarTower_shift 𝓐 A₀ E
  have _ := isScalarTower_shift 𝓐 A₀ L
  have H := R.exists_shift h
  rw [zero_sub] at H
  obtain ⟨R', hr, hp⟩ := H
  obtain ⟨s, hs₁, hs, hs₂⟩ := R'.exists_lInfAlgebroid h ℓ hℓ.q_eq_d
  obtain ⟨hs₂, hs₃⟩ := hs₂ hℓ.strictAnchor
  exact ⟨s, hs₁, hs₂, by rwa [hr] at hs₃, by rwa [hp] at hs⟩

variable {E' V' : Type*} [AddCommGroup E'] [Module k E'] [Module A E'] [IsScalarTower k A E']
variable [Module A₀ E'] [IsScalarTower A₀ A E'] [AddCommGroup V'] [Module A₀ V']
variable {L₀' : Type*} [AddCommGroup L₀'] [Module A₀ L₀']

/-- **Existence of comparisons** (the algebraic form of Theorem `thm:adapted-independence`). For two
adapted resolutions `p : 𝓔 → 𝓛` and `p' : 𝓔' → 𝓛`, with structures `s` and `s'` for which `p[1]` and
`p'[1]` are strict morphisms, there is an `L∞`-morphism `F` over `𝓛[1]`. For every such `F`, the
first component is a quasi-isomorphism. -/
theorem exists_adapted_comparison (h : 𝓐.IsFormAlgebra A₀) {𝓔 : DGModule 𝓐 E} {𝓔' : DGModule 𝓐 E'}
    {𝓛 : DGModule 𝓐 L} {ℓ : LInfAlgebroid 𝓛.shift.toGrModule}
    (R : AdaptedResolution A₀ V L₀ 0 𝓔 𝓛) (R' : AdaptedResolution A₀ V' L₀' 0 𝓔' 𝓛)
    {s : LInfAlgebroid 𝓔.shift.toGrModule} (hs : ∀ x, s.q (ι 𝓔.shift.gr x) = 𝓔.shift.d x)
    {s' : LInfAlgebroid 𝓔'.shift.toGrModule} (hs' : ∀ x, s'.q (ι 𝓔'.shift.gr x) = 𝓔'.shift.d x)
    (hp : IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid (shiftHom 𝓐 R.p))
    (hp' : IsStrictHom s'.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid (shiftHom 𝓐 R'.p)) :
    (∃ F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid,
      ∀ c, shiftHom 𝓐 R'.p (F.F c) = shiftHom 𝓐 R.p (letter 𝓔.shift.gr c)) ∧
    ∀ F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid,
      (∀ c, shiftHom 𝓐 R'.p (F.F c) = shiftHom 𝓐 R.p (letter 𝓔.shift.gr c)) →
        IsQuasiIso 𝓔.shift 𝓔'.shift (F.F ∘ₗ ι 𝓔.shift.gr) := by
  let _ := shiftModule 𝓐 A₀ E
  let _ := shiftModule 𝓐 A₀ E'
  let _ := shiftModule 𝓐 A₀ L
  have _ := isScalarTower_shift 𝓐 A₀ E
  have _ := isScalarTower_shift 𝓐 A₀ E'
  have _ := isScalarTower_shift 𝓐 A₀ L
  obtain ⟨S, -, hS⟩ := R.exists_shift h
  obtain ⟨S', -, hS'⟩ := R'.exists_shift h
  rw [← hS] at hp ⊢
  rw [← hS'] at hp' ⊢
  exact S.exists_comparison h S' hs hs' hp hp'

end Transfer

section Contractible

universe u

variable {k A E E' L A₀ V V' L₀ L₀' : Type u} [Field k] [CharZero k] [Ring A] [Algebra k A]
  {𝓐 : Cdga k A}
variable [AddCommGroup E] [Module k E] [Module A E] [IsScalarTower k A E]
variable [AddCommGroup E'] [Module k E'] [Module A E'] [IsScalarTower k A E']
variable [AddCommGroup L] [Module k L] [Module A L] [IsScalarTower k A L]
variable [CommRing A₀] [Algebra k A₀] [Algebra A₀ A] [IsScalarTower k A₀ A]
variable [Module A₀ E] [IsScalarTower A₀ A E] [Module A₀ E'] [IsScalarTower A₀ A E']
variable [Module A₀ L] [IsScalarTower A₀ A L]
variable [AddCommGroup V] [Module A₀ V] [AddCommGroup V'] [Module A₀ V']
variable [AddCommGroup L₀] [Module A₀ L₀] [AddCommGroup L₀'] [Module A₀ L₀']

/-- **Contractibility of the space of structures** (the algebraic form of the first part of Theorem
`thm:adapted-independence`). Let `p : 𝓔 → 𝓛` be an adapted resolution of a dg Lie algebroid. The
simplicial set of `L∞`-algebroids on `𝓔[1]` with the given differential for which `p[1]` is a strict
morphism is a contractible Kan complex. -/
theorem isContractibleKan_adapted_structures (h : 𝓐.IsFormAlgebra A₀) {𝓔 : DGModule 𝓐 E}
    {𝓛 : DGModule 𝓐 L} {Λ : DGLieAlgebroid 𝓛} {ℓ : LInfAlgebroid 𝓛.shift.toGrModule}
    (hℓ : Λ.IsShift ℓ) (R : AdaptedResolution A₀ V L₀ 0 𝓔 𝓛) :
    IsContractibleKan (structSSet 𝓔.shift ℓ hℓ.q_eq_d (shiftHom 𝓐 R.p)) := by
  let _ := shiftModule 𝓐 A₀ E
  let _ := shiftModule 𝓐 A₀ L
  have _ := isScalarTower_shift 𝓐 A₀ E
  have _ := isScalarTower_shift 𝓐 A₀ L
  obtain ⟨R', -, hR'⟩ := R.exists_shift h
  rw [← hR']
  exact R'.isContractibleKan_structSSet h ℓ hℓ.q_eq_d

/-- **Contractibility of the space of comparisons** (the algebraic form of the second part of
Theorem `thm:adapted-independence`). For two adapted resolutions `p : 𝓔 → 𝓛` and `p' : 𝓔' → 𝓛` of a
dg Lie algebroid with structures for which `p[1]` and `p'[1]` are strict morphisms, the simplicial
set of `L∞`-morphisms over `𝓛[1]` between them is a contractible Kan complex. -/
theorem isContractibleKan_adapted_comparisons (h : 𝓐.IsFormAlgebra A₀) {𝓔 : DGModule 𝓐 E}
    {𝓔' : DGModule 𝓐 E'} {𝓛 : DGModule 𝓐 L} {Λ : DGLieAlgebroid 𝓛}
    {ℓ : LInfAlgebroid 𝓛.shift.toGrModule} (hℓ : Λ.IsShift ℓ)
    (R : AdaptedResolution A₀ V L₀ 0 𝓔 𝓛) (R' : AdaptedResolution A₀ V' L₀' 0 𝓔' 𝓛)
    {s : LInfAlgebroid 𝓔.shift.toGrModule} (hs : ∀ x, s.q (ι 𝓔.shift.gr x) = 𝓔.shift.d x)
    {s' : LInfAlgebroid 𝓔'.shift.toGrModule} (hs' : ∀ x, s'.q (ι 𝓔'.shift.gr x) = 𝓔'.shift.d x)
    (hp : IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid (shiftHom 𝓐 R.p))
    (hp' : IsStrictHom s'.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid (shiftHom 𝓐 R'.p)) :
    IsContractibleKan (homSSet hs hs' 𝓛.shift (shiftHom 𝓐 R.p) (shiftHom 𝓐 R'.p)) := by
  let _ := shiftModule 𝓐 A₀ E
  let _ := shiftModule 𝓐 A₀ E'
  let _ := shiftModule 𝓐 A₀ L
  have _ := isScalarTower_shift 𝓐 A₀ E
  have _ := isScalarTower_shift 𝓐 A₀ E'
  have _ := isScalarTower_shift 𝓐 A₀ L
  obtain ⟨S, -, hS⟩ := R.exists_shift h
  obtain ⟨S', -, hS'⟩ := R'.exists_shift h
  revert hp hp'
  rw [← hS, ← hS']
  intro hp hp'
  exact S.isContractibleKan_homSSet h S' hs hs' hℓ.q_eq_d hp hp'

end Contractible

end HolFol
