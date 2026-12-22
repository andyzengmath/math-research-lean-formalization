module

public import CohesiveK.FreeDouble
public import CohesiveK.ScalarExtension

/-!
# The projective-base retract in Section 2

Import `CohesiveK.ProjectiveRetract` for the algebraic construction in the proof
of Proposition 2.3 of *Topological K-theory of cohesive modules*.

A bounded coefficient module is given by a finite family of projective right
A⁰-modules with their degrees. `Dga.scalar_extension` characterizes its extension
to A by the universal property. `Dga.tensor_grade` identifies the total grading
and `Dga.change_frame` compares choices of free coordinates.

`Dga.projective_retract` constructs a finite free twist containing the given
cohesive module as a closed summand. The result concerns the dg modules and
their maps. Morita invariance and the spectral comparison are further steps.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga

open Module Function MulOpposite

universe u v w t

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {I : Type w} {B : Dga k A}

/-- The doubled frame is free on the two copies of I. -/
def merge (k : Type u) [Field k] [Algebra k A] :
    Double I A ≃ₗ[k] (I ⊕ I → A) where
  toFun z := Sum.elim z.1 z.2
  invFun x := (fun i ↦ x (.inl i), fun i ↦ x (.inr i))
  left_inv _ := rfl
  right_inv _ := by funext i; cases i <;> rfl
  map_add' _ _ := by funext i; cases i <;> rfl
  map_smul' _ _ := by funext i; cases i <;> rfl

def doubleShifts (w : I → ℤ) : I ⊕ I → ℤ := Sum.elim w (fun i ↦ w i - 1)

theorem merge_act (z : Double I A) (a : A) :
    merge k (doubleAct k a z) = act k a (merge k z) := by
  funext i
  cases i <;> rfl

theorem merge_degree (B : Dga k A) (w : I → ℤ) (n : ℤ) (z : Double I A) :
    z ∈ B.doublePiece w n ↔ merge k z ∈ B.piece (doubleShifts w) n := by
  have e (i : I) : n - (w i - 1) = n + 1 - w i := by omega
  constructor
  · intro h
    rintro (i | i)
    · exact h.1 i
    · change z.2 i ∈ B.part (n - (w i - 1))
      rw [e]
      exact h.2 i
  · intro h
    refine ⟨fun i ↦ h (.inl i), fun i ↦ ?_⟩
    rw [← e]
    exact h (.inr i)

theorem merge_base (B : Dga k A) (w : I → ℤ) (z : Double I A) :
    merge k (B.base w z) = B.canonical (doubleShifts w) (merge k z) := by
  funext i
  cases i with
  | inl i => rfl
  | inr i =>
    change -((-1 : k) ^ w i • B.d (z.2 i)) = (-1 : k) ^ (w i - 1) • B.d (z.2 i)
    rw [sub_eq_add_neg, zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
    simp

variable {T : Type t} [Fintype T] {M : T → Type w} [∀ i, AddCommGroup (M i)]
  [∀ i, Module B.coefficientsᵐᵒᵖ (M i)]
  (F G : ∀ i, Frame B.coefficients (M i)) (degree : T → ℤ)

theorem change_degree
    (g : (extended F degree).V →ₗ[Aᵐᵒᵖ] (extended G degree).V)
    (hg : ∀ x, g (unitMap F degree x) = unitMap G degree x)
    (n : ℤ) {x : (extended F degree).V}
    (hx : x.val ∈ B.piece (shifts F degree) n) :
    (g x).val ∈ B.piece (shifts G degree) n := by
  classical
  obtain ⟨a, ha, rfl⟩ := (tensor_grade F degree n x).mp hx
  change (extended G degree).inclusion (g _) ∈ _
  rw [map_sum, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul, hg]
  have hi : (unitMap G degree (coefficientGen F i)).val ∈
      B.piece (shifts G degree) (shifts F degree i) := by
    apply unitMap_degree
    intro j hj
    have ne : j ≠ i.1 := by rintro rfl; exact hj rfl
    exact Pi.single_eq_of_ne ne _
  have e := B.act_mem _ hi (ha i)
  rw [add_sub_cancel] at e
  exact e

/-- The two extended modules are canonically isomorphic as graded right modules. -/
theorem change_frame :
    ∃ e : (extended F degree).V ≃ₗ[Aᵐᵒᵖ] (extended G degree).V,
      (∀ x, e (unitMap F degree x) = unitMap G degree x) ∧
      ∀ n x, x.val ∈ B.piece (shifts F degree) n ↔
        (e x).val ∈ B.piece (shifts G degree) n := by
  obtain ⟨g, hg, _⟩ := scalar_extension F degree (unitMap G degree) (unitMap_linear G degree)
  obtain ⟨h, hh, _⟩ := scalar_extension G degree (unitMap F degree) (unitMap_linear F degree)
  have l : h.comp g = LinearMap.id :=
    (scalar_extension F degree _ (unitMap_linear F degree)).unique
      (fun x ↦ by rw [LinearMap.comp_apply, hg, hh]) (fun _ ↦ rfl)
  have r : g.comp h = LinearMap.id :=
    (scalar_extension G degree _ (unitMap_linear G degree)).unique
      (fun x ↦ by rw [LinearMap.comp_apply, hh, hg]) (fun _ ↦ rfl)
  have hl : LeftInverse h g := fun x ↦ DFunLike.congr_fun l x
  have hr : LeftInverse g h := fun x ↦ DFunLike.congr_fun r x
  refine ⟨LinearEquiv.ofBijective g ⟨hl.injective, hr.surjective⟩, hg, fun n x ↦
    ⟨change_degree F G degree g hg n, ?_⟩⟩
  intro hx
  have e := change_degree G F degree h hh n (x := g x) hx
  rwa [hl x] at e

theorem Twist.square {w : I → ℤ} {α : Module.End k (Double I A)} (h : B.Twist w α)
    (z : Double I A) : (B.base w + α) ((B.base w + α) z) = 0 := by
  simp only [LinearMap.add_apply, map_add, B.base_square, zero_add]
  rw [← add_assoc, add_comm (α (B.base w z)), h.mc]

theorem Twist.total_degree {w : I → ℤ} {α : Module.End k (Double I A)} (h : B.Twist w α)
    {n : ℤ} {z : Double I A} (hz : z ∈ B.doublePiece w n) :
    (B.base w + α) z ∈ B.doublePiece w (n + 1) :=
  add_mem (B.base_degree w n hz) (h.degree n z hz)

/-- The algebraic retract step of Proposition 2.3. T indexes the finitely many
coefficient modules with their degrees. Choose their projective frames over A⁰.
The resulting image represents extension of scalars to A. Every flat connection
on this image is a closed summand of a finite free twisted module. -/
theorem projective_retract (B : Dga k A) (degree : T → ℤ) (M : T → Type w)
    [∀ i, AddCommGroup (M i)] [∀ i, Module B.coefficientsᵐᵒᵖ (M i)]
    [∀ i, Module.Finite B.coefficientsᵐᵒᵖ (M i)]
    [∀ i, Module.Projective B.coefficientsᵐᵒᵖ (M i)] :
    ∃ F : ∀ i, Frame B.coefficients (M i),
      Injective (unitMap F degree) ∧
      (∀ (N : Type*) [AddCommGroup N] [Module Aᵐᵒᵖ N] (f : (∀ i, M i) →+ N),
        (∀ (r : B.coefficients) x, f (op r • x) = op (r : A) • f x) →
        ∃! g : (extended F degree).V →ₗ[Aᵐᵒᵖ] N, ∀ x, g (unitMap F degree x) = f x) ∧
      ∀ C : (extended F degree).Connection,
        ∃ α : Module.End k (Double (Index F) A),
          B.Twist (shifts F degree) α ∧ Nonempty (C.Retraction α) := by
  let F (i : T) : Frame B.coefficients (M i) :=
    Classical.choice (Frame.exists_frame B.coefficients (M i))
  exact ⟨F, unitMap_injective F degree, fun _ _ _ ↦ scalar_extension F degree,
    fun C ↦ C.retract_twisted⟩

end CohesiveK.Dga
