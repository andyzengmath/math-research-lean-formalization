module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.VectorBundle.Basic
public import Resolution.Quadratic.CircleBundle
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Holonomies of vector bundles over the circle

Let `E` be a real vector bundle over the circle `S¹ = ℝ / ℤ` in the sense of Mathlib, that is,
`VectorBundle ℝ F E` for a family `E` of vector spaces over `UnitAddCircle`. An invertible matrix
`A` is a holonomy of `E` if there is a continuous family of linear isomorphisms `φ θ`, `θ ∈ ℝ`, from
`ℝⁿ` to the fibre of `E` at the class of `θ` such that `φ (θ + 1) (A v) = φ θ v` (`IsHolonomy`).
Then the total space of `E` is the quotient of `ℝ × ℝⁿ` by the powers of `(θ, v) ↦ (θ + 1, A v)`. So
`E` is the bundle with the holonomy `A` of `CircleBundle.lean`. This file proves that the
description of the vector bundles over the circle by their holonomies is correct.

* Every real vector bundle over the circle has a holonomy (`exists_isHolonomy`).
* Two vector bundles with the holonomies `A` and `B` are isomorphic if and only if `HolonomyIso A B`
  holds, that is, if there is a continuous family of invertible matrices `g θ` with
  `g (θ + 1) * A = B * g θ` (`bundleIso_iff`).

For the first statement consider the following relation between real numbers `a` and `b`: there is a
family `φ` of linear isomorphisms that is continuous over the interval `[a, b]`. The relation holds
if `a` and `b` are close to each other, because the bundle is locally trivial. It is transitive,
because families over `[a, b]` and `[b, c]` can be glued after the second one is composed with a
constant matrix. Since the real line is connected, the relation holds for all `a` and `b`. The two
ends of a family over `[0, 1]` belong to the same fibre of `E`, and their comparison is the
holonomy `A`. Then `φ (θ + k) = φ θ ∘ A ^ (-k)` for `θ ∈ [0, 1]`, `k ∈ ℤ`, is a family over the real
line.

For the second statement, an isomorphism of the bundles is a family of matrices `g θ` in the
coordinates. Conversely, `g θ` gives an isomorphism of the fibres at the class of `θ`. It is the
same for `θ` and `θ + 1`. The continuity of maps between the total spaces can be checked in the
coordinates, because near every point of the circle there is a continuous lift to the real line.
-/

@[expose] public section

noncomputable section

open Bundle Filter Set Topology
open scoped Matrix MatrixGroups

namespace Resolution

/-! ### Definitions -/

section Definitions

variable {n : Type} [Fintype n] [DecidableEq n] (F : Type*) (E : UnitAddCircle → Type*)
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  (F' : Type*) (E' : UnitAddCircle → Type*) [TopologicalSpace (TotalSpace F' E')]
  [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)]

/-- The matrix `A` is a holonomy of the vector bundle `E` over the circle `ℝ / ℤ`: there is a
continuous family of linear isomorphisms `φ θ`, `θ ∈ ℝ`, from `ℝⁿ` to the fibre of `E` at the class
of `θ` such that `φ (θ + 1) (A v) = φ θ v` for all vectors `v`. So `E` is the quotient of `ℝ × ℝⁿ`
by the powers of `(θ, v) ↦ (θ + 1, A v)`. Here `F` is the model fibre of the bundle, and the
equation is an equation between points of the total space. -/
def IsHolonomy (A : GL n ℝ) : Prop :=
  ∃ φ : ∀ θ : ℝ, (n → ℝ) ≃ₗ[ℝ] E θ,
    (Continuous fun p : ℝ × (n → ℝ) ↦ (⟨p.1, φ p.1 p.2⟩ : TotalSpace F E)) ∧
      ∀ θ v, (⟨(θ + 1 : ℝ), φ (θ + 1) ((A : Matrix n n ℝ) *ᵥ v)⟩ : TotalSpace F E) = ⟨θ, φ θ v⟩

/-- The vector bundles `E` and `E'` over the circle are isomorphic: there is a family of linear
isomorphisms of the fibres such that the resulting map from the total space of `E` to the total
space of `E'` and its inverse are continuous. -/
def BundleIso : Prop :=
  ∃ f : ∀ x, E x ≃ₗ[ℝ] E' x,
    (Continuous fun y : TotalSpace F E ↦ (⟨y.1, f y.1 y.2⟩ : TotalSpace F' E')) ∧
      Continuous fun y : TotalSpace F' E' ↦ (⟨y.1, (f y.1).symm y.2⟩ : TotalSpace F E)

end Definitions

/-! ### Existence of the holonomy -/

/-- The map from `ℝ × ℝⁿ` to the total space that belongs to a family of linear isomorphisms. -/
private abbrev circleHolonomyMap {n : Type} (F : Type*) {E : UnitAddCircle → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] (φ : ∀ θ : ℝ, (n → ℝ) ≃ₗ[ℝ] E θ)
    (p : ℝ × (n → ℝ)) : TotalSpace F E := ⟨p.1, φ p.1 p.2⟩

section Existence

variable {n : Type} {F : Type*} {E : UnitAddCircle → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]

/-- Families of linear isomorphisms over two intervals with a common end can be glued. -/
private theorem circleHolonomy_glue [Finite n] {φ ψ : ∀ θ : ℝ, (n → ℝ) ≃ₗ[ℝ] E θ} {a b c : ℝ}
    (hφ : ContinuousOn (circleHolonomyMap F φ) (Icc a b ×ˢ univ))
    (hψ : ContinuousOn (circleHolonomyMap F ψ) (Icc b c ×ˢ univ)) :
    ∃ χ : ∀ θ : ℝ, (n → ℝ) ≃ₗ[ℝ] E θ,
      ContinuousOn (circleHolonomyMap F χ) (Icc a c ×ˢ univ) := by
  let g : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) := φ b ≪≫ₗ (ψ b).symm
  let χ (θ : ℝ) : (n → ℝ) ≃ₗ[ℝ] E θ := if θ ≤ b then φ θ else g ≪≫ₗ ψ θ
  have cg : Continuous g := g.toLinearMap.continuous_of_finiteDimensional
  have on : ContinuousOn (fun p : ℝ × (n → ℝ) ↦ circleHolonomyMap F ψ (p.1, g p.2))
      (Icc b c ×ˢ univ) :=
    hψ.comp (continuous_fst.prodMk (cg.comp continuous_snd)).continuousOn
      fun p hp ↦ ⟨hp.1, trivial⟩
  have left : ContinuousOn (circleHolonomyMap F χ) (Icc a b ×ˢ univ) :=
    hφ.congr fun p hp ↦ by simp [circleHolonomyMap, χ, hp.1.2]
  have right : ContinuousOn (circleHolonomyMap F χ) (Icc b c ×ˢ univ) := by
    refine on.congr fun p hp ↦ ?_
    rcases hp.1.1.eq_or_lt with h | h
    · obtain ⟨θ, v⟩ := p
      obtain rfl : b = θ := h
      simp [circleHolonomyMap, χ, g]
    · simp [circleHolonomyMap, χ, h.not_ge]
  refine ⟨χ, (left.union_of_isClosed right (isClosed_Icc.prod isClosed_univ)
    (isClosed_Icc.prod isClosed_univ)).mono ?_⟩
  rw [← union_prod]
  exact prod_mono_left Icc_subset_Icc_union_Icc

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- Near every point of the real line there is a continuous family of linear isomorphisms. -/
private theorem circleHolonomy_local (b : (n → ℝ) ≃L[ℝ] F) (x : ℝ) :
    ∃ U ∈ 𝓝 x, ∃ φ : ∀ θ : ℝ, (n → ℝ) ≃ₗ[ℝ] E θ,
      ContinuousOn (circleHolonomyMap F φ) (U ×ˢ univ) := by
  classical
  let e := trivializationAt F E (x : UnitAddCircle)
  let U : Set ℝ := {θ | (θ : UnitAddCircle) ∈ e.baseSet}
  let φ (θ : ℝ) : (n → ℝ) ≃ₗ[ℝ] E θ := b.toLinearEquiv ≪≫ₗ
    if h : (θ : UnitAddCircle) ∈ e.baseSet then (e.linearEquivAt ℝ _ h).symm
    else ((trivializationAt F E (θ : UnitAddCircle)).linearEquivAt ℝ _
      (mem_baseSet_trivializationAt F E _)).symm
  have cont : Continuous fun θ : ℝ ↦ (θ : UnitAddCircle) := AddCircle.continuous_mk' 1
  refine ⟨U, (e.open_baseSet.preimage cont).mem_nhds (mem_baseSet_trivializationAt F E _), φ, ?_⟩
  have on : ContinuousOn (fun p : ℝ × (n → ℝ) ↦
      (⟨p.1, e.symm (p.1 : UnitAddCircle) (b p.2)⟩ : TotalSpace F E)) (U ×ˢ univ) :=
    e.continuousOn_symm.comp (f := fun p : ℝ × (n → ℝ) ↦ ((p.1 : UnitAddCircle), b p.2))
      ((cont.comp continuous_fst).prodMk (b.continuous.comp continuous_snd)).continuousOn
      fun p hp ↦ ⟨hp.1, trivial⟩
  refine on.congr fun p hp ↦ ?_
  have h : (p.1 : UnitAddCircle) ∈ e.baseSet := hp.1
  simp [circleHolonomyMap, φ, h]

/-- Over every bounded interval there is a continuous family of linear isomorphisms. -/
private theorem circleHolonomy_Icc [Finite n] (b : (n → ℝ) ≃L[ℝ] F) (x y : ℝ) :
    ∃ φ : ∀ θ : ℝ, (n → ℝ) ≃ₗ[ℝ] E θ,
      ContinuousOn (circleHolonomyMap F φ) (Icc x y ×ˢ univ) := by
  refine PreconnectedSpace.induction₂' (fun x y : ℝ ↦ ∃ φ : ∀ θ : ℝ, (n → ℝ) ≃ₗ[ℝ] E θ,
    ContinuousOn (circleHolonomyMap F φ) (Icc x y ×ˢ univ)) (fun x ↦ ?_) ⟨fun x y z ↦ ?_⟩ x y
  · obtain ⟨U, hU, φ, hφ⟩ := circleHolonomy_local (E := E) b x
    obtain ⟨l, u, hx, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact ⟨⟨φ, hφ.mono (prod_mono_left ((Icc_subset_Ioo hx.1 hy.2).trans sub))⟩,
      ⟨φ, hφ.mono (prod_mono_left ((Icc_subset_Ioo hy.1 hx.2).trans sub))⟩⟩
  · rintro ⟨φ, hφ⟩ ⟨ψ, hψ⟩
    exact circleHolonomy_glue hφ hψ

variable [Fintype n] [DecidableEq n]

/-- The comparison of the ends of a family of linear isomorphisms over the interval `[0, 1]` is a
holonomy, and the family can be extended to the real line. -/
private theorem circleHolonomy_exists (b : (n → ℝ) ≃L[ℝ] F) :
    ∃ A : GL n ℝ, IsHolonomy F E A := by
  obtain ⟨φ, hφ⟩ := circleHolonomy_Icc (E := E) b 0 1
  have one : ((0 : ℝ) : UnitAddCircle) = ((1 : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_period, AddCircle.coe_zero]
  let a : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) := φ 0 ≪≫ₗ .cast one ≪≫ₗ (φ 1).symm
  have ha (v : n → ℝ) : circleHolonomyMap F φ (1, a v) = circleHolonomyMap F φ (0, v) := by
    simp [circleHolonomyMap, a]
  let χ (θ : ℝ) : (n → ℝ) ≃ₗ[ℝ] E θ :=
    (a ^ (-⌊θ⌋)) ≪≫ₗ φ (Int.fract θ) ≪≫ₗ .cast (AddCircle.coe_fract θ)
  have hχ (θ : ℝ) (v : n → ℝ) : circleHolonomyMap F χ (θ, v) =
      circleHolonomyMap F φ (Int.fract θ, (a ^ (-⌊θ⌋)) v) := by
    simp [circleHolonomyMap, χ]
  have on (k : ℤ) : ContinuousOn (circleHolonomyMap F χ) (Icc (k : ℝ) (k + 1) ×ˢ univ) := by
    have ck : Continuous (a ^ (-k)) := (a ^ (-k)).toLinearMap.continuous_of_finiteDimensional
    have cont : ContinuousOn (fun p : ℝ × (n → ℝ) ↦
        circleHolonomyMap F φ (p.1 - k, (a ^ (-k)) p.2)) (Icc (k : ℝ) (k + 1) ×ˢ univ) := by
      refine hφ.comp ((continuous_fst.sub continuous_const).prodMk
        (ck.comp continuous_snd)).continuousOn fun p hp ↦ ?_
      exact ⟨⟨sub_nonneg.mpr hp.1.1, sub_le_iff_le_add'.mpr hp.1.2⟩, trivial⟩
    refine cont.congr fun ⟨θ, v⟩ hp ↦ ?_
    beta_reduce
    rw [hχ]
    rcases hp.1.2.lt_or_eq with lt | rfl
    · rw [Int.fract, Int.floor_eq_iff.mpr ⟨hp.1.1, lt⟩]
    · rw [Int.floor_add_one, Int.floor_intCast, Int.fract_add_one, Int.fract_intCast,
        add_sub_cancel_left, ← ha, ← mul_apply_eq_comp, ← zpow_one_add]
      congr 4
      ring
  let A : GL n ℝ := Matrix.GeneralLinearGroup.toLin.symm
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (n → ℝ)).symm a)
  have hA (v : n → ℝ) : (A : Matrix n n ℝ) *ᵥ v = a v := LinearMap.toMatrix'_mulVec _ _
  refine ⟨A, χ, continuous_iff_continuousAt.mpr fun p ↦ ?_, fun θ v ↦ ?_⟩
  · have both := (on (⌊p.1⌋ - 1)).union_of_isClosed (on ⌊p.1⌋) (isClosed_Icc.prod isClosed_univ)
      (isClosed_Icc.prod isClosed_univ)
    refine both.continuousAt (mem_of_superset (prod_mem_nhds (Ioo_mem_nhds
      ((sub_one_lt _).trans_le (Int.floor_le p.1)) (Int.lt_floor_add_one p.1)) univ_mem) ?_)
    rw [← union_prod]
    refine prod_mono_left fun θ hθ ↦ ?_
    push_cast
    rcases le_total θ ⌊p.1⌋ with h | h
    · exact .inl ⟨hθ.1.le, by simpa using h⟩
    · exact .inr ⟨h, hθ.2.le⟩
  · change circleHolonomyMap F χ (θ + 1, (A : Matrix n n ℝ) *ᵥ v) = circleHolonomyMap F χ (θ, v)
    rw [hχ, hχ, hA, Int.fract_add_one, Int.floor_add_one, ← mul_apply_eq_comp, ← zpow_add_one]
    congr 4
    ring

end Existence

/-- **Every real vector bundle over the circle has a holonomy.** The size of the matrix is the rank
of the bundle. -/
theorem exists_isHolonomy (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (E : UnitAddCircle → Type*) [TopologicalSpace (TotalSpace F E)]
    [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] :
    ∃ A : GL (Fin (Module.finrank ℝ F)) ℝ, IsHolonomy F E A :=
  circleHolonomy_exists (Module.finBasis ℝ F).equivFunL.symm

/-! ### Isomorphic bundles -/

variable {m n : Type} [Fintype n]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : UnitAddCircle → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {F' : Type*} {E' : UnitAddCircle → Type*} [TopologicalSpace (TotalSpace F' E')]
  [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)]

/-- The coordinates of a continuous function with values in the total space, with respect to a
continuous family of linear isomorphisms, are continuous. -/
private theorem circleHolonomy_coord {φ : ∀ θ : ℝ, (n → ℝ) ≃ₗ[ℝ] E θ}
    (hφ : Continuous (circleHolonomyMap F φ)) {X : Type*} [TopologicalSpace X] {τ : X → ℝ}
    {u : X → n → ℝ} {x₀ : X} (hτ : ContinuousAt τ x₀)
    (h : ContinuousAt (fun x ↦ circleHolonomyMap F φ (τ x, u x)) x₀) : ContinuousAt u x₀ := by
  let e := trivializationAt F E (τ x₀ : UnitAddCircle)
  have mem : (τ x₀ : UnitAddCircle) ∈ e.baseSet := mem_baseSet_trivializationAt F E _
  let L (θ : ℝ) : (n → ℝ) →L[ℝ] F :=
    LinearMap.toContinuousLinearMap (e.linearMapAt ℝ (θ : UnitAddCircle) ∘ₗ (φ θ).toLinearMap)
  have cont : Continuous fun θ : ℝ ↦ (θ : UnitAddCircle) := AddCircle.continuous_mk' 1
  have near : ∀ᶠ θ : ℝ in 𝓝 (τ x₀), (θ : UnitAddCircle) ∈ e.baseSet :=
    (e.open_baseSet.preimage cont).mem_nhds mem
  have eq {θ : ℝ} (hθ : (θ : UnitAddCircle) ∈ e.baseSet) (v : n → ℝ) :
      L θ v = (e (circleHolonomyMap F φ (θ, v))).2 :=
    congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) e hθ) (φ θ v)
  have inv {θ : ℝ} (hθ : (θ : UnitAddCircle) ∈ e.baseSet) :
      ∃ M : (n → ℝ) ≃L[ℝ] F, (M : (n → ℝ) →L[ℝ] F) = L θ :=
    ⟨(φ θ ≪≫ₗ e.linearEquivAt ℝ _ hθ).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun v ↦ (eq hθ v).symm⟩
  have cL : ContinuousAt L (τ x₀) := by
    refine continuousAt_clm_apply.mpr fun v ↦ ?_
    have at₀ : ContinuousAt (fun θ ↦ circleHolonomyMap F φ (θ, v)) (τ x₀) :=
      (hφ.comp (continuous_id.prodMk continuous_const)).continuousAt
    exact ((FiberBundle.continuousAt_totalSpace F _).mp at₀).2.congr
      (near.mono fun θ hθ ↦ (eq hθ v).symm)
  have cinv : ContinuousAt (fun x ↦ (L (τ x)).inverse) x₀ := by
    refine ContinuousAt.comp (g := ContinuousLinearMap.inverse) ?_ (cL.comp hτ)
    obtain ⟨M, hM⟩ := inv mem
    exact hM ▸ (contDiffAt_map_inverse (n := 0) M).continuousAt
  refine (cinv.clm_apply ((FiberBundle.continuousAt_totalSpace F _).mp h).2).congr
    ((hτ.eventually near).mono fun x hx ↦ ?_)
  obtain ⟨M, hM⟩ := inv hx
  change (L (τ x)).inverse (e (circleHolonomyMap F φ (τ x, u x))).2 = u x
  rw [← eq hx, ← hM, ContinuousLinearMap.inverse_equiv]
  exact M.symm_apply_apply _

/-- A map of the total spaces that is given in the coordinates by a continuous family of matrices is
continuous. -/
private theorem circleHolonomy_continuous {φ : ∀ θ : ℝ, (n → ℝ) ≃ₗ[ℝ] E θ}
    {ψ : ∀ θ : ℝ, (m → ℝ) ≃ₗ[ℝ] E' θ} (hφ : Continuous (circleHolonomyMap F φ))
    (hψ : Continuous (circleHolonomyMap F' ψ)) {g : ℝ → Matrix m n ℝ} (hg : Continuous g)
    {f : TotalSpace F E → TotalSpace F' E'}
    (h : ∀ θ v, f (circleHolonomyMap F φ (θ, v)) = circleHolonomyMap F' ψ (θ, g θ *ᵥ v)) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : ℝ, (θ₀ : UnitAddCircle) = y₀.1 := QuotientAddGroup.mk_surjective _
  let τ (y : TotalSpace F E) : ℝ := AddCircle.equivIco 1 (θ₀ - 1 / 2) y.1
  have surj (θ : ℝ) (y : TotalSpace F E) (hy : (θ : UnitAddCircle) = y.1) :
      ∃ v, circleHolonomyMap F φ (θ, v) = y := by
    obtain ⟨x, w⟩ := y
    obtain rfl : (θ : UnitAddCircle) = x := hy
    exact ⟨(φ θ).symm w, by simp [circleHolonomyMap]⟩
  choose u hu using fun y ↦ surj (τ y) y AddCircle.coe_equivIco
  have ne : y₀.1 ≠ ((θ₀ - 1 / 2 : ℝ) : UnitAddCircle) := by
    intro eq
    rw [← hθ₀, AddCircle.coe_sub, eq_comm, sub_eq_self, AddCircle.coe_eq_zero_iff] at eq
    obtain ⟨k, hk⟩ := eq
    have : (2 * k : ℝ) = 1 := by rw [zsmul_eq_mul, mul_one] at hk; rw [hk]; norm_num
    have : 2 * k = 1 := by exact_mod_cast this
    lia
  have cτ : ContinuousAt τ y₀ := continuousAt_subtypeVal.comp
    ((AddCircle.continuousAt_equivIco 1 _ ne).comp (FiberBundle.continuous_proj F E).continuousAt)
  have cu : ContinuousAt u y₀ :=
    circleHolonomy_coord hφ cτ (continuousAt_id.congr (.of_forall fun y ↦ (hu y).symm))
  have cont : Continuous fun p : ℝ × (n → ℝ) ↦ circleHolonomyMap F' ψ (p.1, g p.1 *ᵥ p.2) :=
    hψ.comp (continuous_fst.prodMk ((hg.comp continuous_fst).matrix_mulVec continuous_snd))
  refine (cont.continuousAt.comp (cτ.prodMk cu)).congr (.of_forall fun y ↦ ?_)
  exact (h _ _).symm.trans (congrArg f (hu y))

variable [Fintype m] [DecidableEq m] [DecidableEq n] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [∀ x, TopologicalSpace (E' x)] [FiberBundle F' E'] [VectorBundle ℝ F' E']

/-- **Two vector bundles over the circle are isomorphic if and only if their holonomies describe
isomorphic bundles.** -/
theorem bundleIso_iff {A : GL n ℝ} {B : GL m ℝ} (hA : IsHolonomy F E A) (hB : IsHolonomy F' E' B) :
    BundleIso F E F' E' ↔ HolonomyIso (A : Matrix n n ℝ) (B : Matrix m m ℝ) := by
  obtain ⟨φ, hφ, eφ⟩ := hA
  obtain ⟨ψ, hψ, eψ⟩ := hB
  refine ⟨fun ⟨f, cf, cf'⟩ ↦ ?_, fun ⟨g, h, cg, ch, hg, gh, eq⟩ ↦ ?_⟩
  · let G (θ : ℝ) : (n → ℝ) ≃ₗ[ℝ] (m → ℝ) := φ θ ≪≫ₗ f θ ≪≫ₗ (ψ θ).symm
    have cG (v : n → ℝ) : Continuous fun θ ↦ G θ v := by
      refine continuous_iff_continuousAt.mpr fun θ ↦ circleHolonomy_coord hψ continuousAt_id ?_
      have := cf.comp (hφ.comp (continuous_id.prodMk (continuous_const (y := v))))
      refine Continuous.continuousAt (this.congr fun θ ↦ ?_)
      simp [circleHolonomyMap, G]
    have cG' (v : m → ℝ) : Continuous fun θ ↦ (G θ).symm v := by
      refine continuous_iff_continuousAt.mpr fun θ ↦ circleHolonomy_coord hφ continuousAt_id ?_
      have := cf'.comp (hψ.comp (continuous_id.prodMk (continuous_const (y := v))))
      refine Continuous.continuousAt (this.congr fun θ ↦ ?_)
      simp [circleHolonomyMap, G]
    refine ⟨fun θ ↦ LinearMap.toMatrix' (G θ).toLinearMap,
      fun θ ↦ LinearMap.toMatrix' (G θ).symm.toLinearMap,
      continuous_matrix fun i j ↦ (continuous_apply i).comp (cG _),
      continuous_matrix fun i j ↦ (continuous_apply i).comp (cG' _), fun θ ↦ ?_, fun θ ↦ ?_,
      fun θ ↦ Matrix.mulVec_injective (funext fun v ↦ ?_)⟩
    · rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
    · rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
        LinearMap.toMatrix'_mulVec]
      refine (ψ (θ + 1)).injective (TotalSpace.mk_injective (F := F') _ ?_)
      have := congrArg (fun y : TotalSpace F E ↦ (⟨y.1, f y.1 y.2⟩ : TotalSpace F' E')) (eφ θ v)
      rw [eψ]
      simpa only [G, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        LinearEquiv.apply_symm_apply] using this
  · -- the pairs of points of the fibres over the class of `θ` that correspond to each other
    let R (θ : ℝ) : Set (TotalSpace F E × TotalSpace F' E') :=
      range fun v ↦ (circleHolonomyMap F φ (θ, v), circleHolonomyMap F' ψ (θ, g θ *ᵥ v))
    have per : Function.Periodic R 1 := fun θ ↦ by
      have surj : Function.Surjective fun v ↦ (A : Matrix n n ℝ) *ᵥ v := fun v ↦
        ⟨((A⁻¹ : GL n ℝ) : Matrix n n ℝ) *ᵥ v, by
          beta_reduce
          rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]⟩
      refine (surj.range_comp _).symm.trans (congrArg range (funext fun v ↦ Prod.ext (eφ θ v) ?_))
      change circleHolonomyMap F' ψ (θ + 1, g (θ + 1) *ᵥ ((A : Matrix n n ℝ) *ᵥ v)) = _
      rw [Matrix.mulVec_mulVec, eq, ← Matrix.mulVec_mulVec]
      exact eψ θ _
    have indep {θ θ' : ℝ} (h : (θ : UnitAddCircle) = θ') : R θ = R θ' :=
      (per.lift_coe θ).symm.trans ((congrArg per.lift h).trans (per.lift_coe θ'))
    have ex (x : UnitAddCircle) : ∃ f : E x ≃ₗ[ℝ] E' x, ∀ (θ : ℝ) v y,
        circleHolonomyMap F φ (θ, v) = ⟨x, y⟩ →
          (⟨x, f y⟩ : TotalSpace F' E') = circleHolonomyMap F' ψ (θ, g θ *ᵥ v) := by
      obtain ⟨θ₀, rfl⟩ := QuotientAddGroup.mk_surjective x
      refine ⟨(φ θ₀).symm ≪≫ₗ Matrix.toLin'OfInv (hg θ₀) (gh θ₀) ≪≫ₗ ψ θ₀, fun θ v y h ↦ ?_⟩
      obtain ⟨w, hw⟩ :
          (circleHolonomyMap F φ (θ, v), circleHolonomyMap F' ψ (θ, g θ *ᵥ v)) ∈ R θ₀ :=
        indep (congrArg TotalSpace.proj h) ▸ mem_range_self v
      have eq : φ θ₀ w = y := TotalSpace.mk_injective _ ((congrArg Prod.fst hw).trans h)
      refine Eq.trans ?_ (congrArg Prod.snd hw)
      simp only [← eq, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      rfl
    choose f hf using ex
    refine ⟨f, circleHolonomy_continuous hφ hψ cg fun θ v ↦ hf _ θ v _ rfl,
      circleHolonomy_continuous hψ hφ ch fun θ v ↦ ?_⟩
    have := hf _ θ (h θ *ᵥ v) _ rfl
    rw [Matrix.mulVec_mulVec, gh, Matrix.one_mulVec] at this
    exact congrArg (TotalSpace.mk (F := F) _)
      ((f _).symm_apply_eq.mpr (TotalSpace.mk_injective _ this).symm)

end Resolution
