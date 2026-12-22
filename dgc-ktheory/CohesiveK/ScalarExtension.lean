module

public import CohesiveK.ProjectiveFrame

/-!
# Extension of scalars for projective right modules

The image of the matrix over A has the universal property of E ⊗_{A⁰} A.
The proof uses the finite projective frames, with the order of the factors
kept explicit. Neither commutativity nor flatness over A⁰ enters the argument.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga

open Module Function MulOpposite

universe u v w t

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Dga k A} {T : Type t} {M : T → Type w} [∀ i, AddCommGroup (M i)]
  [∀ i, Module B.coefficientsᵐᵒᵖ (M i)] (F : ∀ i, Frame B.coefficients (M i))
  (degree : T → ℤ)

/-- Coordinates of an original coefficient vector in the extended free frame. -/
def coords (x : ∀ t, M t) (i : Index F) : A := ((F i.1).embed (x i.1) i.2).unop

theorem coords_fixed (x : ∀ t, M t) : matrix F (coords F x) = coords F x := by
  funext ⟨t, i⟩
  rw [matrix_apply]
  simpa [coords] using congrArg (fun r : B.coefficients ↦ (r : A))
    ((F t).coeff_identity i (x t))

/-- The unit map E → E ⊗_{A⁰} A. -/
def unitMap : (∀ t, M t) →+ (extended F degree).V where
  toFun x := ⟨coords F x, _, coords_fixed F x⟩
  map_zero' := by
    apply Subtype.ext
    funext i
    simp [coords]
  map_add' x y := by
    apply Subtype.ext
    funext i
    simp [coords]

theorem unitMap_apply (x : ∀ t, M t) (i : Index F) :
    (unitMap F degree x).val i = ((F i.1).embed (x i.1) i.2).unop := rfl

theorem unitMap_linear (r : B.coefficients) (x : ∀ t, M t) :
    unitMap F degree (op r • x) = op (r : A) • unitMap F degree x := by
  apply Subtype.ext
  funext i
  rw [unitMap_apply, Projector.smul_apply, unitMap_apply, Pi.smul_apply, map_smul,
    Pi.smul_apply, smul_eq_mul, unop_mul, unop_op, Subalgebra.coe_mul, unop_op]

theorem unitMap_degree (n : ℤ) (x : ∀ t, M t) (hx : ∀ t, degree t ≠ n → x t = 0) :
    (unitMap F degree x).val ∈ B.piece (shifts F degree) n := by
  rintro ⟨t, i⟩
  rw [unitMap_apply]
  by_cases eq : degree t = n
  · change _ ∈ B.part (n - degree t)
    rw [eq, sub_self]
    exact ((F t).embed (x t) i).unop.property
  · simp [hx t eq]

theorem unitMap_injective : Injective (unitMap F degree) := by
  intro x y h
  funext t
  apply (F t).split.injective
  funext i
  have e := congrArg (fun z : (extended F degree).V ↦ z.val ⟨t, i⟩) h
  exact unop_injective (Subtype.ext e)

variable [Fintype T]

open scoped Classical in
/-- The coefficient vector associated to a single free generator. -/
def coefficientGen (i : Index F) : ∀ t, M t :=
  Pi.single i.1 ((F i.1).gen i.2)

theorem resolve_coefficients (x : ∀ t, M t) :
    ∑ i : Index F, (F i.1).embed (x i.1) i.2 • coefficientGen F i = x := by
  classical
  funext t
  rw [Finset.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single t]
  · simpa [coefficientGen] using (F t).resolve (x t)
  · intro s _ h
    simp [coefficientGen, Pi.single_eq_of_ne h.symm]
  · simp

omit [Fintype T] in
open scoped Classical in
theorem unitMap_gen (i : Index F) :
    unitMap F degree (coefficientGen F i) =
      (extended F degree).retract (Pi.single i 1) := by
  classical
  apply Subtype.ext
  funext j
  obtain ⟨t, i⟩ := i
  obtain ⟨s, j⟩ := j
  change coords F (coefficientGen F ⟨t, i⟩) ⟨s, j⟩ =
    matrix F (Pi.single ⟨t, i⟩ 1) ⟨s, j⟩
  rw [matrix_apply]
  by_cases eq : s = t
  · subst s
    simp [coords, coefficientGen, Pi.single_apply, Frame.entry]
  · have ne (l : Fin (F s).size) : (⟨s, l⟩ : Index F) ≠ ⟨t, i⟩ :=
      fun e ↦ eq (congrArg Sigma.fst e)
    simp [coords, coefficientGen, Pi.single_eq_of_ne eq, Pi.single_eq_of_ne (ne _)]

theorem resolve_extended (x : (extended F degree).V) :
    ∑ i : Index F, op (x.val i) • unitMap F degree (coefficientGen F i) = x := by
  classical
  have term (i : Index F) :
      op (x.val i) • unitMap F degree (coefficientGen F i) =
        (extended F degree).retract (act k (x.val i) (Pi.single i 1)) := by
    rw [unitMap_gen, Projector.retract_act]
    rfl
  have e : ∑ i, act k (x.val i) (Pi.single i 1) = x.val := by
    funext j
    simp [act, Finset.sum_apply, Pi.single_apply]
  simp only [term, ← map_sum, e]
  exact (extended F degree).retract_inclusion x

omit [Fintype T] in
theorem gen_degree (i : Index F) :
    (unitMap F degree (coefficientGen F i)).val ∈
      B.piece (shifts F degree) (shifts F degree i) := by
  classical
  apply unitMap_degree
  intro t ht
  have ne : t ≠ i.1 := by rintro rfl; exact ht rfl
  exact Pi.single_eq_of_ne ne _

/-- The projected grading is exactly the total tensor grading. Every degree-n
vector is a sum of degree-wᵢ generators multiplied by forms of degree n − wᵢ. -/
theorem tensor_grade (n : ℤ) (x : (extended F degree).V) :
    x.val ∈ B.piece (shifts F degree) n ↔
      ∃ a : Index F → A, (∀ i, a i ∈ B.part (n - shifts F degree i)) ∧
        ∑ i, op (a i) • unitMap F degree (coefficientGen F i) = x := by
  refine ⟨fun hx ↦ ⟨x.val, hx, resolve_extended F degree x⟩, ?_⟩
  rintro ⟨a, ha, rfl⟩
  change (extended F degree).inclusion _ ∈ _
  rw [map_sum]
  apply Submodule.sum_mem
  intro i _
  have e := B.act_mem _ (gen_degree F degree i) (ha i)
  rw [add_sub_cancel] at e
  exact e

variable {N : Type*} [AddCommGroup N] [Module Aᵐᵒᵖ N]

/-- The adjunction property of extension of scalars, for every right A-module N. -/
theorem scalar_extension (f : (∀ t, M t) →+ N)
    (hf : ∀ (r : B.coefficients) x, f (op r • x) = op (r : A) • f x) :
    ∃! g : (extended F degree).V →ₗ[Aᵐᵒᵖ] N, ∀ x, g (unitMap F degree x) = f x := by
  let g : (extended F degree).V →ₗ[Aᵐᵒᵖ] N :=
    { toFun := fun y ↦ ∑ i : Index F, op (y.val i) • f (coefficientGen F i)
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a x ↦ by simp [Projector.smul_apply, op_mul, mul_smul, Finset.smul_sum] }
  have e (x : ∀ t, M t) : g (unitMap F degree x) = f x := by
    have eq := congrArg f (resolve_coefficients F x)
    rw [map_sum] at eq
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) eq
    have h := hf ((F i.1).embed (x i.1) i.2).unop (coefficientGen F i)
    rw [op_unop] at h
    exact h.symm
  refine ⟨g, e, fun h he ↦ ?_⟩
  apply LinearMap.ext
  intro x
  conv_lhs => rw [← resolve_extended F degree x, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, he]

end CohesiveK.Dga
