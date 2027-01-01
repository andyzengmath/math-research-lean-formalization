module

public import GlobalResolutions.CohesiveBase
public import GlobalResolutions.BalancedValues
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# Graded finitely generated projective modules

Let `A` be a commutative algebra over the real numbers, for example the algebra of the smooth
functions on a manifold.

* `GlobalResolutions.GradedProjective A` is the type of the finitely generated projective
  `A`-modules `V` with a grading by the integers. They are bounded, because each of the finitely
  many generators has finitely many components (`GradedProjective.exists_bounds`).
* Let `𝓑` be a commutative dg algebra with a homomorphism `f` from `A` to its part of degree zero.
  The graded right `𝓑`-module `V ⊗_A B` is `GradedProjective.tensor V f`, on the real vector space
  `GradedProjective.Tensor V f`, and the element `x ⊗ b` is `GradedProjective.tmul V f x b`.
* For a subspace `S` of `B` the span `V ⊗ S` of the elements `x ⊗ b` with `b ∈ S` is
  `GradedProjective.tensorSpan V f S`.
-/

@[expose] public section

noncomputable section

open HolFol GlobalResolutions.Kernel.Balanced

namespace GlobalResolutions

universe u v w

/-! ### Components of a grading -/

namespace Kernel.Balanced.Grading

variable {M : Type*} [AddCommGroup M] [Module ℝ M] (G : Grading M)

/-- The component of degree `i` of an element. -/
def component (i : ℤ) : M →ₗ[ℝ] M := G.liftPieces fun j => if j = i then LinearMap.id else 0

theorem component_of_mem (i : ℤ) {j : ℤ} {x : M} (hx : x ∈ G.part j) :
    G.component i x = if j = i then x else 0 := by
  rw [component, G.liftPieces_of_mem _ hx]
  split <;> rfl

theorem component_of_mem_same {i : ℤ} {x : M} (hx : x ∈ G.part i) : G.component i x = x :=
  (G.component_of_mem i hx).trans (ite_eq_left rfl)

/-- The component of degree `i` belongs to the part of degree `i`. -/
theorem component_mem (i : ℤ) (x : M) : G.component i x ∈ G.part i := by
  induction x using G.induction with
  | add u v hu hv => rw [map_add]; exact add_mem hu hv
  | hom j x hx =>
    rw [G.component_of_mem i hx]
    split
    · rename_i h
      exact h ▸ hx
    · exact zero_mem _

/-- An element has only finitely many nonzero components. -/
theorem finite_component (x : M) : {i | G.component i x ≠ 0}.Finite := by
  induction x using G.induction with
  | hom j x hx =>
    refine (Set.finite_singleton j).subset fun i hi => ?_
    by_contra hij
    exact hi ((G.component_of_mem i hx).trans (ite_eq_right (Ne.symm hij)))
  | add u v hu hv =>
    refine (hu.union hv).subset fun i hi => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hi (by rw [map_add, h.1, h.2, add_zero])

end Kernel.Balanced.Grading

/-! ### Graded modules -/

/-- A finitely generated projective module over the commutative algebra `A` with a grading by the
integers. If `A` is the algebra of the smooth functions on a manifold, then these are the modules of
the sections of graded vector bundles of bounded rank with finitely many nonzero degrees. -/
structure GradedProjective (A : Type u) [CommRing A] [Algebra ℝ A] where
  /-- The underlying module. -/
  carrier : Type w
  [addCommGroup : AddCommGroup carrier]
  [moduleReal : Module ℝ carrier]
  [module : Module A carrier]
  [isScalarTower : IsScalarTower ℝ A carrier]
  /-- The grading. -/
  grade : Grading carrier
  /-- The homogeneous parts are `A`-submodules. -/
  smul_mem : ∀ {i : ℤ} {x : carrier}, x ∈ grade.part i → ∀ a : A, a • x ∈ grade.part i
  [finite : Module.Finite A carrier]
  [projective : Module.Projective A carrier]

namespace GradedProjective

variable {A : Type u} [CommRing A] [Algebra ℝ A]

instance : CoeSort (GradedProjective.{u, w} A) (Type w) := ⟨carrier⟩

attribute [instance] addCommGroup moduleReal module isScalarTower finite projective

variable (V : GradedProjective.{u, w} A)

/-- The component of degree `i` of an element, as an `A`-linear map. -/
def component (i : ℤ) : V →ₗ[A] V where
  __ := V.grade.component i
  map_smul' a x := by
    change V.grade.component i (a • x) = a • V.grade.component i x
    induction x using V.grade.induction with
    | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]
    | hom j x hx =>
      rw [V.grade.component_of_mem i (V.smul_mem hx a), V.grade.component_of_mem i hx]
      split
      · rfl
      · exact (smul_zero a).symm

/-- The sign operator `x ↦ (-1) ^ |x| x` is `A`-linear. -/
theorem parity_smul (a : A) (x : V) : V.grade.parity (a • x) = a • V.grade.parity x := by
  induction x using V.grade.induction with
  | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]
  | hom j x hx =>
    rw [V.grade.parity_of_mem hx, V.grade.parity_of_mem (V.smul_mem hx a), smul_comm]

/-- A graded finitely generated module has nonzero elements only in finitely many degrees. -/
theorem finite_degrees : {i | V.grade.part i ≠ ⊥}.Finite := by
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule A V).FG)
  refine (S.finite_toSet.biUnion fun x _ => V.grade.finite_component x).subset fun i hi => ?_
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at h
  have h0 : V.component i = 0 := LinearMap.ext_on hS fun x hx => h x hx
  refine hi ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
  exact (V.grade.component_of_mem_same hx).symm.trans (LinearMap.congr_fun h0 x)

/-- A graded finitely generated module is bounded. -/
theorem exists_bounds : ∃ a b : ℤ, a ≤ b ∧ (∀ i < a, V.grade.part i = ⊥) ∧
    ∀ i, b < i → V.grade.part i = ⊥ := by
  obtain ⟨a, ha⟩ := V.finite_degrees.bddBelow
  obtain ⟨b, hb⟩ := V.finite_degrees.bddAbove
  refine ⟨min a b, b, min_le_right a b, fun i hi => ?_, fun i hi => ?_⟩
  · by_contra h
    exact absurd (ha h) (not_le.2 (hi.trans_le (min_le_left a b)))
  · by_contra h
    exact absurd (hb h) (not_le.2 hi)

/-- The module `V` as a graded right module over `A`, which is concentrated in degree zero. -/
def right : Right (RingGrade.base A) V := Right.ofModule (RingGrade.base_zero A) V.grade V.smul_mem

/-- The right action of `A` on `V` is the multiplication by scalars. -/
theorem right_act (x : V) (a : A) : V.right.act x a = a • x := rfl

/-! ### The tensor product with a dg algebra -/

variable {B : Type v} [Ring B] [Algebra ℝ B] {𝓑 : Cdga ℝ B} (f : 𝓑.Functions A)

/-- The real vector space `V ⊗_A B`. -/
abbrev Tensor : Type (max w v) := Extension V.right f.scalarMap

/-- The graded right `𝓑`-module `V ⊗_A B`. The degree of `x ⊗ b` is the sum of the degrees of `x`
and `b`. -/
abbrev tensor : Right 𝓑.ringGrade (V.Tensor f) := extend V.right f.scalarMap

/-- The element `x ⊗ b` of `V ⊗_A B`. -/
abbrev tmul : V →ₗ[ℝ] B →ₗ[ℝ] V.Tensor f := gen V.right f.scalarMap

theorem act_tmul (x : V) (b c : B) : (V.tensor f).act (V.tmul f x b) c = V.tmul f x (b * c) :=
  extend_act_gen V.right f.scalarMap x b c

theorem tmul_eq_act (x : V) (b : B) : V.tmul f x b = (V.tensor f).act (V.tmul f x 1) b :=
  gen_eq_act V.right f.scalarMap x b

theorem smul_tmul (a : A) (x : V) (b : B) :
    V.tmul f (a • x) b = V.tmul f x (f.toAlgHom a * b) :=
  balance V.right f.scalarMap x a b

/-- The action of a function on `V ⊗_A B` from the right is the action on the factor `V`. -/
theorem smul_tmul_eq_act (a : A) (x : V) (b : B) :
    V.tmul f (a • x) b = (V.tensor f).act (V.tmul f x b) (f.toAlgHom a) := by
  rw [smul_tmul, act_tmul, f.mul_comm]

variable {V} in
theorem tmul_mem {i j : ℤ} {x : V} {b : B} (hx : x ∈ V.grade.part i) (hb : b ∈ 𝓑.gr j) :
    V.tmul f x b ∈ (V.tensor f).grade.part (i + j) :=
  gen_mem V.right f.scalarMap hx hb

variable {V} in
theorem tmul_one_mem {i : ℤ} {x : V} (hx : x ∈ V.grade.part i) :
    V.tmul f x 1 ∈ (V.tensor f).grade.part i :=
  gen_one_mem V.right f.scalarMap hx

variable {V f} in
/-- To prove a property of all elements of `V ⊗_A B`, it is enough to consider the elements `x ⊗ b`
with homogeneous `x` and `b`, and sums. -/
@[elab_as_elim]
theorem tensor_induction {P : V.Tensor f → Prop} (z : V.Tensor f)
    (tmul : ∀ (i j : ℤ) (x : V) (b : B), x ∈ V.grade.part i → b ∈ 𝓑.gr j → P (V.tmul f x b))
    (add : ∀ u v, P u → P v → P (u + v)) : P z := by
  induction z using gen_induction V.right f.scalarMap with
  | add u v hu hv => exact add u v hu hv
  | one x b =>
    induction x using V.grade.induction with
    | add u v hu hv => rw [map_add, LinearMap.add_apply]; exact add _ _ hu hv
    | hom i x hx =>
      induction b using 𝓑.ringGrade.grade.induction with
      | add u v hu hv => rw [map_add]; exact add _ _ hu hv
      | hom j b hb => exact tmul i j x b hx hb

/-! ### Elements with coefficients in a subspace -/

/-- The span `V ⊗ S` of the elements `x ⊗ b` of `V ⊗_A B` with `b ∈ S`, for a subspace `S`
of `B`. -/
def tensorSpan (S : Submodule ℝ B) : Submodule ℝ (V.Tensor f) :=
  Submodule.map₂ (V.tmul f) ⊤ S

variable {V f} {S S' : Submodule ℝ B}

theorem tmul_mem_tensorSpan (x : V) {b : B} (hb : b ∈ S) : V.tmul f x b ∈ V.tensorSpan f S :=
  Submodule.apply_mem_map₂ _ Submodule.mem_top hb

/-- A subspace of `V ⊗_A B` contains `V ⊗ S` if it contains the elements `x ⊗ b` with `b ∈ S`. -/
theorem tensorSpan_le {T : Submodule ℝ (V.Tensor f)} :
    V.tensorSpan f S ≤ T ↔ ∀ x : V, ∀ b ∈ S, V.tmul f x b ∈ T :=
  Submodule.map₂_le.trans ⟨fun h x => h x Submodule.mem_top, fun h x _ => h x⟩

theorem tensorSpan_mono (h : S ≤ S') : V.tensorSpan f S ≤ V.tensorSpan f S' :=
  Submodule.map₂_le_map₂_right h

variable (V f) in
theorem tensorSpan_top : V.tensorSpan f ⊤ = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun z => ?_
  induction z using gen_induction V.right f.scalarMap with
  | one x b => exact tmul_mem_tensorSpan x Submodule.mem_top
  | add u v hu hv => exact add_mem hu hv

/-- If the right multiplication with `c` maps `S` to `S'`, then it maps `V ⊗ S` to `V ⊗ S'`. -/
theorem act_mem_tensorSpan {c : B} (h : ∀ b ∈ S, b * c ∈ S') {z : V.Tensor f}
    (hz : z ∈ V.tensorSpan f S) : (V.tensor f).act z c ∈ V.tensorSpan f S' := by
  have h' : V.tensorSpan f S ≤ (V.tensorSpan f S').comap ((V.tensor f).act.flip c) :=
    tensorSpan_le.2 fun x b hb => by
      rw [Submodule.mem_comap, LinearMap.flip_apply, act_tmul]
      exact tmul_mem_tensorSpan x (h b hb)
  exact h' hz

/-- Suppose that `S` contains the homogeneous components of its elements. Then a homogeneous element
of `V ⊗ S` of degree `n` is a sum of elements `x ⊗ b` such that `x` and `b ∈ S` are homogeneous and
the sum of their degrees is `n`. -/
theorem mem_span_of_mem_tensorSpan
    (hS : ∀ b ∈ S, ∀ j, (DirectSum.decompose 𝓑.gr b j : B) ∈ S) {n : ℤ} {z : V.Tensor f}
    (hz : z ∈ V.tensorSpan f S) (hn : z ∈ (V.tensor f).grade.part n) :
    z ∈ Submodule.span ℝ {y | ∃ (i j : ℤ) (x : V) (b : B), x ∈ V.grade.part i ∧ b ∈ 𝓑.gr j ∧
      b ∈ S ∧ i + j = n ∧ y = V.tmul f x b} := by
  have h : V.tensorSpan f S ≤ (Submodule.span ℝ {y | ∃ (i j : ℤ) (x : V) (b : B),
      x ∈ V.grade.part i ∧ b ∈ 𝓑.gr j ∧ b ∈ S ∧ i + j = n ∧ y = V.tmul f x b}).comap
      ((V.tensor f).grade.component n) := by
    classical
    refine tensorSpan_le.2 fun x b hb => ?_
    rw [← DirectSum.sum_support_decompose 𝓑.gr b, map_sum]
    refine sum_mem fun j _ => ?_
    have hj := (DirectSum.decompose 𝓑.gr b j).2
    induction x using V.grade.induction with
    | add u v hu hv => rw [map_add, LinearMap.add_apply]; exact add_mem hu hv
    | hom i x hx =>
      rw [Submodule.mem_comap, (V.tensor f).grade.component_of_mem n (tmul_mem f hx hj)]
      split
      · exact Submodule.subset_span ⟨i, j, x, _, hx, hj, hS b hb j, ‹_›, rfl⟩
      · exact zero_mem _
  rw [← (V.tensor f).grade.component_of_mem_same hn]
  exact h hz

end GradedProjective

end GlobalResolutions
