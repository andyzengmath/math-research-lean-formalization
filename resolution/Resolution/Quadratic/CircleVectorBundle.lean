module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.VectorBundle.Constructions
public import Resolution.Quadratic.CircleHolonomy
public import Resolution.Quadratic.CircleKTheory

/-!
# Vector bundles over the circle and their classes in the real K-theory

In `CircleKTheory.lean` the group `KO⁰(S¹)` is defined by means of invertible matrices, the
holonomies of the bundles. This file shows that it is the Grothendieck group of the isomorphism
classes of real vector bundles over the circle in the sense of Mathlib.

* Every invertible matrix `A` is the holonomy of a real vector bundle over the circle, the bundle
  `(holonomyCore A).Fiber` (`isHolonomy_holonomyCore`).
* The block sum of the holonomies of two vector bundles is a holonomy of their direct sum
  (`IsHolonomy.prod`). The identity matrix is a holonomy of the trivial bundle
  (`isHolonomy_trivial`), and the Möbius line bundle, the bundle with the holonomy `-1`, is not
  trivial (`not_bundleIso_mobius`).
* By `exists_isHolonomy` and `bundleIso_iff` in `CircleHolonomy.lean` every real vector bundle `E`
  over the circle has a class `vectorBundleClass F E` in `KO⁰(S¹)`. Two bundles have the same class
  if and only if they are isomorphic (`vectorBundleClass_eq_iff`), the class of a direct sum is the
  sum of the classes (`vectorBundleClass_prod`), and every element of `KO⁰(S¹)` is the difference of
  the classes of two bundles (`exists_vectorBundleClass_sub`).

The bundle with the holonomy `A` is given by trivializations and changes of coordinates. For every
real number `a` a point `x` of the circle has a unique lift `circleLift a x` in the interval
`[a, a + 1)`, and it depends continuously on `x` if `x` is not the class of `a`. In the quotient of
`ℝ × ℝⁿ` by the powers of `(θ, v) ↦ (θ + 1, A v)` every vector over `x` is the class of
`(circleLift a x, v)` for a unique `v`, its coordinates in the trivialization over the complement of
the class of `a`. So the change of coordinates from `a` to `b` is the matrix `A ^ k` for the integer
`k = circleLift b x - circleLift a x`, which is a locally constant function of `x`.
-/

@[expose] public section

noncomputable section

open Bundle Filter Topology
open scoped Matrix MatrixGroups

namespace Resolution

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-! ### The bundle with a given holonomy -/

/-- If two real numbers define the same point of the circle, then their difference is an
integer. -/
private theorem circleVectorBundle_sub {s t : ℝ} (h : (s : UnitAddCircle) = t) :
    ((⌊s - t⌋ : ℤ) : ℝ) = s - t := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [← hk, zsmul_eq_mul, mul_one, Int.floor_intCast]

private theorem circleVectorBundle_mul (A : GL n ℝ) {s t u : ℝ} (h : (s : UnitAddCircle) = t)
    (h' : (t : UnitAddCircle) = u) (v : n → ℝ) :
    (A ^ ⌊s - t⌋ : GL n ℝ).val *ᵥ ((A ^ ⌊t - u⌋ : GL n ℝ).val *ᵥ v) =
      (A ^ ⌊s - u⌋ : GL n ℝ).val *ᵥ v := by
  have : ((⌊s - t⌋ + ⌊t - u⌋ : ℤ) : ℝ) = (⌊s - u⌋ : ℤ) := by
    rw [Int.cast_add, circleVectorBundle_sub h, circleVectorBundle_sub h',
      circleVectorBundle_sub (h.trans h'), sub_add_sub_cancel]
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← zpow_add, Int.cast_injective this]

/-- The integral part of a continuous function with integral values is locally constant. So every
function of it is continuous. -/
private theorem circleVectorBundle_continuousAt {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → ℝ} {x₀ : X} (hf : ContinuousAt f x₀)
    (h : ∀ x, ((⌊f x⌋ : ℤ) : ℝ) = f x) (g : ℤ → Y) : ContinuousAt (fun x ↦ g ⌊f x⌋) x₀ := by
  refine (continuousAt_const (y := g ⌊f x₀⌋)).congr ?_
  filter_upwards [hf.eventually (Metric.ball_mem_nhds (f x₀) one_pos)] with x hx
  rw [Real.dist_eq, ← h x, ← h x₀] at hx
  have : |⌊f x⌋ - ⌊f x₀⌋| < 1 := by exact_mod_cast hx
  rw [sub_eq_zero.mp (Int.abs_lt_one_iff.mp this)]

private theorem circleVectorBundle_ne (θ : ℝ) :
    (θ : UnitAddCircle) ≠ ((θ + 1 / 2 : ℝ) : UnitAddCircle) := by
  intro h
  have := circleVectorBundle_sub h.symm
  rw [add_sub_cancel_left] at this
  norm_num at this

/-- The real number in the interval `[a, a + 1)` that defines the point `x` of the circle. -/
def circleLift (a : ℝ) (x : UnitAddCircle) : ℝ := AddCircle.equivIco 1 a x

theorem coe_circleLift (a : ℝ) (x : UnitAddCircle) : (circleLift a x : UnitAddCircle) = x :=
  AddCircle.coe_equivIco

theorem continuousAt_circleLift {a : ℝ} {x : UnitAddCircle} (h : x ≠ a) :
    ContinuousAt (circleLift a) x :=
  continuousAt_subtypeVal.comp (AddCircle.continuousAt_equivIco 1 a h)

/-- The vector bundle over the circle with the holonomy `A`, given by changes of coordinates. For
every real number `a` it has a trivialization over the complement of the class of `a`. If `v` are
the coordinates of a vector for the lift `θ` of a point of the circle, then `A ^ k v` are its
coordinates for the lift `θ + k`. -/
def holonomyCore (A : GL n ℝ) : VectorBundleCore ℝ UnitAddCircle (n → ℝ) ℝ where
  baseSet a := {(a : UnitAddCircle)}ᶜ
  isOpen_baseSet _ := isOpen_compl_singleton
  indexAt x := circleLift 0 x + 1 / 2
  mem_baseSet_at x := by
    have := circleVectorBundle_ne (circleLift 0 x)
    rwa [coe_circleLift] at this
  coordChange a b x := LinearMap.toContinuousLinearMap
    ((A ^ ⌊circleLift b x - circleLift a x⌋ : GL n ℝ) : Matrix n n ℝ).mulVecLin
  coordChange_self a x _ v := by simp
  continuousOn_coordChange a b x hx := by
    exact (circleVectorBundle_continuousAt
      ((continuousAt_circleLift hx.2).sub (continuousAt_circleLift hx.1))
      (fun y ↦ circleVectorBundle_sub ((coe_circleLift b y).trans (coe_circleLift a y).symm))
      fun k ↦ LinearMap.toContinuousLinearMap
        ((A ^ k : GL n ℝ) : Matrix n n ℝ).mulVecLin).continuousWithinAt
  coordChange_comp a b c x _ v := by
    exact circleVectorBundle_mul A ((coe_circleLift c x).trans (coe_circleLift b x).symm)
      ((coe_circleLift b x).trans (coe_circleLift a x).symm) v

private theorem circleVectorBundle_mk (A : GL n ℝ) {x y : UnitAddCircle} (h : x = y) (v : n → ℝ) :
    (⟨x, v⟩ : TotalSpace (n → ℝ) (holonomyCore A).Fiber) = ⟨y, v⟩ := by
  subst h
  rfl

/-- **Every invertible matrix is the holonomy of a real vector bundle over the circle.** -/
theorem isHolonomy_holonomyCore (A : GL n ℝ) : IsHolonomy (n → ℝ) (holonomyCore A).Fiber A := by
  let i (x : UnitAddCircle) : ℝ := (holonomyCore A).indexAt x
  let C (θ : ℝ) : GL n ℝ := A ^ ⌊circleLift (i θ) (θ : UnitAddCircle) - θ⌋
  let φ (θ : ℝ) : (n → ℝ) ≃ₗ[ℝ] (holonomyCore A).Fiber (θ : UnitAddCircle) :=
    Matrix.toLin'OfInv (Units.inv_mul (C θ)) (Units.mul_inv (C θ))
  have cont : Continuous fun θ : ℝ ↦ (θ : UnitAddCircle) := AddCircle.continuous_mk' 1
  refine ⟨φ, continuous_iff_continuousAt.mpr fun p ↦
    (FiberBundle.continuousAt_totalSpace (n → ℝ) _).mpr
      ⟨(cont.comp continuous_fst).continuousAt, ?_⟩, fun θ v ↦ ?_⟩
  · have lift : ContinuousAt (fun θ : ℝ ↦ circleLift (i p.1) (θ : UnitAddCircle) - θ) p.1 :=
      ((continuousAt_circleLift ((holonomyCore A).mem_baseSet_at p.1)).comp
        cont.continuousAt).sub continuousAt_id
    have pow := circleVectorBundle_continuousAt lift
      (fun θ ↦ circleVectorBundle_sub (coe_circleLift _ _))
      fun k ↦ LinearMap.toContinuousLinearMap ((A ^ k : GL n ℝ) : Matrix n n ℝ).mulVecLin
    refine ((pow.comp continuousAt_fst).clm_apply continuousAt_snd).congr (.of_forall fun q ↦ ?_)
    exact (circleVectorBundle_mul A ((coe_circleLift _ _).trans (coe_circleLift _ _).symm)
      (coe_circleLift _ _) q.2).symm
  · have x : ((θ + 1 : ℝ) : UnitAddCircle) = θ := AddCircle.coe_add_period 1 θ
    refine (circleVectorBundle_mk A x _).trans (congrArg (TotalSpace.mk _) ?_)
    change (A ^ ⌊circleLift (i (θ + 1 : ℝ)) ((θ + 1 : ℝ) : UnitAddCircle) - (θ + 1)⌋ :
      GL n ℝ).val *ᵥ (A.val *ᵥ v) = (A ^ ⌊circleLift (i θ) (θ : UnitAddCircle) - θ⌋ :
        GL n ℝ).val *ᵥ v
    rw [x, ← sub_sub, Int.floor_sub_one, Matrix.mulVec_mulVec, ← Units.val_mul, zpow_sub_one,
      inv_mul_cancel_right]

/-- The identity matrix is a holonomy of the trivial bundle. -/
theorem isHolonomy_trivial : IsHolonomy (n → ℝ) (Trivial UnitAddCircle (n → ℝ)) (1 : GL n ℝ) := by
  have cont : Continuous fun θ : ℝ ↦ (θ : UnitAddCircle) := AddCircle.continuous_mk' 1
  let e := Trivial.homeomorphProd UnitAddCircle (n → ℝ)
  exact ⟨fun _ ↦ .refl ℝ (n → ℝ),
    e.symm.continuous.comp ((cont.comp continuous_fst).prodMk continuous_snd),
    fun θ v ↦ e.injective (Prod.ext (AddCircle.coe_add_period 1 θ) (Matrix.one_mulVec v))⟩

/-- The Möbius line bundle, the line bundle with the holonomy `-1`, is not isomorphic to the trivial
line bundle. -/
theorem not_bundleIso_mobius : ¬ BundleIso (Fin 1 → ℝ) (holonomyCore (-1 : GL (Fin 1) ℝ)).Fiber
    (Fin 1 → ℝ) (Trivial UnitAddCircle (Fin 1 → ℝ)) := by
  intro h
  have sign := ((bundleIso_iff (isHolonomy_holonomyCore _) isHolonomy_trivial).mp h).detSign_eq
  rw [detSign_neg_one, map_one] at sign
  exact absurd sign (by decide)

/-! ### Direct sums -/

private theorem circleVectorBundle_prod {F F' : Type*} {E : UnitAddCircle → Type*}
    {E' : UnitAddCircle → Type*} {x x' : UnitAddCircle} {v : E x} {v' : E x'} {w : E' x}
    {w' : E' x'} (h : (⟨x, v⟩ : TotalSpace F E) = ⟨x', v'⟩)
    (h' : (⟨x, w⟩ : TotalSpace F' E') = ⟨x', w'⟩) :
    (⟨x, (v, w)⟩ : TotalSpace (F × F') (E ×ᵇ E')) = ⟨x', (v', w')⟩ := by
  obtain rfl : x = x' := congrArg TotalSpace.proj h
  rw [TotalSpace.mk_injective _ h, TotalSpace.mk_injective _ h']

section Sum

variable {F : Type*} {E : UnitAddCircle → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  {F' : Type*} {E' : UnitAddCircle → Type*} [TopologicalSpace (TotalSpace F' E')]
  [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)]

/-- The block sum of the holonomies of two vector bundles is a holonomy of their direct sum. -/
theorem IsHolonomy.prod {A : GL n ℝ} {B : GL m ℝ} (hA : IsHolonomy F E A)
    (hB : IsHolonomy F' E' B) : IsHolonomy (F × F') (E ×ᵇ E') (blockSum A B) := by
  obtain ⟨φ, hφ, eφ⟩ := hA
  obtain ⟨ψ, hψ, eψ⟩ := hB
  refine ⟨fun θ ↦ LinearEquiv.sumArrowLequivProdArrow n m ℝ ℝ ≪≫ₗ (φ θ).prodCongr (ψ θ),
    (FiberBundle.Prod.isInducing_diag F E F' E').continuous_iff.mpr (.prodMk ?_ ?_), fun θ v ↦ ?_⟩
  · exact hφ.comp (continuous_fst.prodMk (continuous_pi fun i ↦
      (continuous_apply (Sum.inl i)).comp continuous_snd))
  · exact hψ.comp (continuous_fst.prodMk (continuous_pi fun i ↦
      (continuous_apply (Sum.inr i)).comp continuous_snd))
  · have left : (fun i ↦ ((blockSum A B).val *ᵥ v) (Sum.inl i)) = A.val *ᵥ (v ∘ Sum.inl) := by
      ext i
      simp [blockSum, Matrix.fromBlocks_mulVec]
    have right : (fun i ↦ ((blockSum A B).val *ᵥ v) (Sum.inr i)) = B.val *ᵥ (v ∘ Sum.inr) := by
      ext i
      simp [blockSum, Matrix.fromBlocks_mulVec]
    exact circleVectorBundle_prod
      ((congrArg (fun w ↦ (⟨_, φ (θ + 1) w⟩ : TotalSpace F E)) left).trans (eφ θ _))
      ((congrArg (fun w ↦ (⟨_, ψ (θ + 1) w⟩ : TotalSpace F' E')) right).trans (eψ θ _))

end Sum

/-! ### The class of a vector bundle -/

section Class

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (E : UnitAddCircle → Type*) [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  (F' : Type*) [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  (E' : UnitAddCircle → Type*) [TopologicalSpace (TotalSpace F' E')]
  [∀ x, TopologicalSpace (E' x)] [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)]
  [FiberBundle F' E'] [VectorBundle ℝ F' E']

/-- The class in `KO⁰(S¹)` of the real vector bundle `E` over the circle with the model fibre `F`.
It is the class of a holonomy of `E`. -/
def vectorBundleClass : KOCircle := koClass (exists_isHolonomy F E).choose

/-- The rank of the class of a vector bundle is the dimension of the fibres. -/
theorem koRank_vectorBundleClass : koRank (vectorBundleClass F E) = Module.finrank ℝ F :=
  (koRank_koClass _).trans (by rw [Fintype.card_fin])

/-- **Two vector bundles over the circle have the same class in `KO⁰(S¹)` if and only if they are
isomorphic.** -/
theorem vectorBundleClass_eq_iff :
    vectorBundleClass F E = vectorBundleClass F' E' ↔ BundleIso F E F' E' :=
  koClass_eq_iff.trans (bundleIso_iff (exists_isHolonomy F E).choose_spec
    (exists_isHolonomy F' E').choose_spec).symm

variable {F E} in
/-- The class of a vector bundle is the class of each of its holonomies. -/
theorem IsHolonomy.vectorBundleClass_eq {A : GL n ℝ} (h : IsHolonomy F E A) :
    vectorBundleClass F E = koClass A :=
  koClass_eq_iff.mpr ((bundleIso_iff (exists_isHolonomy F E).choose_spec h).mp
    ⟨fun _ ↦ .refl ℝ _, continuous_id, continuous_id⟩)

/-- The class of the direct sum of two vector bundles is the sum of the classes. -/
theorem vectorBundleClass_prod : vectorBundleClass (F × F') (E ×ᵇ E') =
    vectorBundleClass F E + vectorBundleClass F' E' :=
  ((exists_isHolonomy F E).choose_spec.prod
    (exists_isHolonomy F' E').choose_spec).vectorBundleClass_eq.trans (koClass_blockSum _ _)

end Class

/-- Every element of `KO⁰(S¹)` is the difference of the classes of two real vector bundles over the
circle. -/
theorem exists_vectorBundleClass_sub (x : KOCircle) :
    ∃ (r s : ℕ) (A : GL (Fin r) ℝ) (B : GL (Fin s) ℝ),
      vectorBundleClass (Fin r → ℝ) (holonomyCore A).Fiber -
        vectorBundleClass (Fin s → ℝ) (holonomyCore B).Fiber = x := by
  obtain ⟨r, s, A, B, h⟩ := exists_koClass_sub x
  refine ⟨r, s, A, B, ?_⟩
  rw [(isHolonomy_holonomyCore A).vectorBundleClass_eq,
    (isHolonomy_holonomyCore B).vectorBundleClass_eq, h]

end Resolution
