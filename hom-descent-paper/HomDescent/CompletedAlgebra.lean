module

public import HomDescent.BalancedConnection
public import Mathlib.Topology.DenseEmbedding

/-!
# The curved algebra on a completed coefficient space

The continuous operations agree with the smooth operations on a dense
linear image. Density in each homogeneous subspace also transports the
grade laws and the parity signs, even for a projection with a kernel.
-/

@[expose] public section

noncomputable section
namespace HomDescent

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]

/-- Continuous extensions on a normed vector space with a closed grading. -/
structure CompletedAlgebra (D : Curved.Coefficients A) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℂ V] where
  proj : A →L[ℂ] V
  dense : DenseRange proj
  mul : V →L[ℂ] V →L[ℂ] V
  parity : V →L[ℂ] V
  d : V →L[ℂ] V
  mul_proj : ∀ a b, mul (proj a) (proj b) = proj (a * b)
  parity_proj : ∀ a, parity (proj a) = proj (D.parity a)
  d_proj : ∀ a, d (proj a) = proj (D.d a)
  grade : ℤ → Submodule ℂ V
  spans : (⨆ i, grade i) = ⊤
  closed : ∀ i, IsClosed (grade i : Set V)
  grade_proj : ∀ i a, a ∈ D.grade i → proj a ∈ grade i
  grade_dense : ∀ i, (grade i : Set V) ⊆ closure (proj '' (D.grade i : Set A))

namespace CompletedAlgebra

variable {D : Curved.Coefficients A} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] (C : CompletedAlgebra D V)

private theorem continuous_product {X : Type*} [TopologicalSpace X] {f g : X → V}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x ↦ C.mul (f x) (g x) :=
  (C.mul.continuous.comp hf).clm_apply hg

theorem assoc (x y z : V) : C.mul (C.mul x y) z = C.mul x (C.mul y z) := by
  refine C.dense.induction_on₃ ?_ ?_ x y z
  · exact isClosed_eq
      (C.continuous_product (C.continuous_product continuous_fst continuous_snd.fst)
        continuous_snd.snd)
      (C.continuous_product continuous_fst
        (C.continuous_product continuous_snd.fst continuous_snd.snd))
  · intro a b c
    rw [C.mul_proj, C.mul_proj, C.mul_proj, C.mul_proj, mul_assoc]

theorem left_unit (x : V) : C.mul (C.proj 1) x = x := by
  refine C.dense.induction_on x (isClosed_eq (C.mul (C.proj 1)).continuous continuous_id) ?_
  intro a
  rw [C.mul_proj, one_mul]

theorem right_unit (x : V) : C.mul x (C.proj 1) = x := by
  refine C.dense.induction_on x (isClosed_eq (C.mul.flip (C.proj 1)).continuous continuous_id) ?_
  intro a
  rw [C.mul_proj, mul_one]

/-- The same vector space with the multiplication extended from the smooth algebra. -/
def K (_ : CompletedAlgebra D V) := V

instance : NormedAddCommGroup C.K := inferInstanceAs (NormedAddCommGroup V)
instance : NormedSpace ℂ C.K := inferInstanceAs (NormedSpace ℂ V)
instance [CompleteSpace V] : CompleteSpace C.K := inferInstanceAs (CompleteSpace V)

instance : Ring C.K where
  __ := (inferInstance : AddCommGroup C.K)
  mul x y := C.mul x y
  one := C.proj 1
  mul_assoc := C.assoc
  one_mul := C.left_unit
  mul_one := C.right_unit
  mul_zero x := map_zero (C.mul x)
  zero_mul x := map_zero (C.mul.flip x)
  left_distrib x y z := map_add (C.mul x) y z
  right_distrib x y z := map_add (C.mul.flip z) x y

instance : Algebra ℂ C.K :=
  Algebra.ofModule (A := C.K) (fun r x y ↦ map_smul (C.mul.flip y) r x)
    (fun r x y ↦ map_smul (C.mul x) r y)

instance : ContinuousMul C.K where
  continuous_mul := C.continuous_product continuous_fst continuous_snd

/-- Coordinates for using the algebra in completed projective tensors. -/
def equiv : C.K ≃L[ℂ] V := ContinuousLinearEquiv.refl ℂ V

theorem mul_eq (x y : C.K) : C.mul (C.equiv x) (C.equiv y) = C.equiv (x * y) := rfl

/-- Extend a closed property from smooth coefficients of one fixed degree. -/
theorem on_grade {i : ℤ} {x : V} (hx : x ∈ C.grade i) {p : V → Prop}
    (hp : IsClosed {y | p y}) (h : ∀ a, a ∈ D.grade i → p (C.proj a)) : p x := by
  refine closure_minimal ?_ hp (C.grade_dense i hx)
  rintro _ ⟨a, ha, rfl⟩
  exact h a ha

theorem mul_grade {i j : ℤ} {x y : V} (hx : x ∈ C.grade i) (hy : y ∈ C.grade j) :
    C.mul x y ∈ C.grade (i + j) := by
  refine C.on_grade hx (p := fun u ↦ C.mul u y ∈ C.grade (i + j))
    ((C.closed _).preimage (C.mul.flip y).continuous) ?_
  intro a ha
  refine C.on_grade hy (p := fun v ↦ C.mul (C.proj a) v ∈ C.grade (i + j))
    ((C.closed _).preimage (C.mul _).continuous) ?_
  intro b hb
  rw [C.mul_proj]
  exact C.grade_proj _ _ (D.mul_grade ha hb)

theorem sign (i : ℤ) (x : V) (hx : x ∈ C.grade i) :
    C.parity x = (-1 : ℂ) ^ i • x := by
  refine C.on_grade hx (p := fun y ↦ C.parity y = (-1 : ℂ) ^ i • y)
    (isClosed_eq C.parity.continuous (continuous_const.smul continuous_id)) ?_
  intro a ha
  rw [C.parity_proj, D.sign _ _ ha, map_smul]

theorem d_grade (i : ℤ) (x : V) (hx : x ∈ C.grade i) : C.d x ∈ C.grade (i + 1) := by
  refine C.on_grade hx (p := fun y ↦ C.d y ∈ C.grade (i + 1))
    ((C.closed _).preimage C.d.continuous) ?_
  intro a ha
  rw [C.d_proj]
  exact C.grade_proj _ _ (D.d_grade _ _ ha)

theorem parity_one : C.parity (C.proj 1) = C.proj 1 := by
  rw [C.parity_proj, map_one]

theorem parity_mul (x y : V) :
    C.parity (C.mul x y) = C.mul (C.parity x) (C.parity y) := by
  refine C.dense.induction_on₂ ?_ ?_ x y
  · exact isClosed_eq
      (C.parity.continuous.comp (C.continuous_product continuous_fst continuous_snd))
      (C.continuous_product (C.parity.continuous.comp continuous_fst)
        (C.parity.continuous.comp continuous_snd))
  · intro a b
    rw [C.mul_proj, C.parity_proj, map_mul, C.parity_proj, C.parity_proj, C.mul_proj]

theorem leibniz (x y : V) :
    C.d (C.mul x y) = C.mul (C.d x) y + C.mul (C.parity x) (C.d y) := by
  refine C.dense.induction_on₂ ?_ ?_ x y
  · exact isClosed_eq (C.d.continuous.comp (C.continuous_product continuous_fst continuous_snd))
      ((C.continuous_product (C.d.continuous.comp continuous_fst) continuous_snd).add
        (C.continuous_product (C.parity.continuous.comp continuous_fst)
          (C.d.continuous.comp continuous_snd)))
  · intro a b
    rw [C.mul_proj, C.d_proj, D.leibniz, map_add, C.d_proj, C.parity_proj, C.d_proj,
      C.mul_proj, C.mul_proj]

theorem square (x : V) :
    C.d (C.d x) = C.mul (C.proj D.c) x - C.mul x (C.proj D.c) := by
  refine C.dense.induction_on x ?_ ?_
  · exact isClosed_eq (C.d.continuous.comp C.d.continuous)
      ((C.mul (C.proj D.c)).continuous.sub (C.mul.flip (C.proj D.c)).continuous)
  intro a
  rw [C.d_proj, C.d_proj, D.square, map_sub, C.mul_proj, C.mul_proj]

/-- The completed left curved differential graded algebra. -/
def coefficients : Curved.Coefficients C.K where
  grade := C.grade
  spans := C.spans
  one_grade := C.grade_proj 0 1 D.one_grade
  mul_grade := fun hx hy ↦ C.mul_grade hx hy
  parity := AlgHom.ofLinearMap (A := C.K) (B := C.K) C.parity.toLinearMap
    C.parity_one C.parity_mul
  continuous_parity := C.parity.continuous
  sign := C.sign
  c := C.proj D.c
  c_grade := C.grade_proj 2 D.c D.c_grade
  d := C.d
  d_grade := C.d_grade
  leibniz := C.leibniz
  square := C.square
  bianchi := by
    change C.d (C.proj D.c) = 0
    rw [C.d_proj, D.bianchi, map_zero]

theorem grade_iff (i : ℤ) (x : C.K) :
    C.equiv x ∈ C.grade i ↔ x ∈ C.coefficients.grade i := Iff.rfl

/-- The projection to the completed algebra preserves the differential and curvature. -/
def projection : CoefficientProjection D C.coefficients where
  coeff := AlgHom.ofLinearMap (B := C.K) C.proj.toLinearMap rfl fun a b ↦ (C.mul_proj a b).symm
  dense := C.dense
  grade := C.grade_proj
  chain := C.d_proj
  curvature := rfl

theorem continuous_projection : Continuous C.projection.coeff := C.proj.continuous

theorem equiv_projection (a : A) : C.equiv (C.projection.coeff a) = C.proj a := rfl

end CompletedAlgebra
end HomDescent
