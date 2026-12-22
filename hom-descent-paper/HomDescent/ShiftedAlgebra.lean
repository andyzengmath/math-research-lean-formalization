module

public import HomDescent.FormGrade
public import HomDescent.FormBounds
public import HomDescent.CompletedAlgebra

/-!
# The shifted Banach curved differential graded algebras

At level n the differential loses one seminorm index precisely when it
raises form degree by one. The two factors of an ordinary product both
project to the output index. Extension on the dense smooth image supplies
the algebra structure and the transition maps on every level.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FormScale

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {b N : ℕ} (F : FormScale D b N)

theorem ext_read {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {f g : F.V n →L[ℂ] Y} (h : ∀ a, f (F.read n a) = g (F.read n a)) : f = g :=
  (F.total n).ext_read h

def down {m n : ℕ} (h : n ≤ m) : F.V m →L[ℂ] F.V n :=
  (F.total m).extend (F.read n) ⟨1, fun x ↦ by rw [one_mul]; exact F.norm_mono h x⟩

theorem down_read {m n : ℕ} (h : n ≤ m) (a : A) :
    F.down h (F.read m a) = F.read n a :=
  (F.total m).extend_read (F.read n) ⟨1, fun x ↦ by rw [one_mul]; exact F.norm_mono h x⟩ a

theorem down_self (n : ℕ) : F.down (le_refl n) = ContinuousLinearMap.id ℂ _ :=
  F.ext_read (fun a ↦ F.down_read _ a)

theorem down_comp {l m n : ℕ} (h : n ≤ m) (g : m ≤ l) :
    F.down (h.trans g) = (F.down h).comp (F.down g) := by
  apply F.ext_read
  intro x
  rw [ContinuousLinearMap.comp_apply, F.down_read, F.down_read, F.down_read]

theorem down_norm {m n : ℕ} (h : n ≤ m) : ‖F.down h‖ ≤ 1 :=
  (F.total m).norm_extend_le (F.read n)
    ⟨1, fun x ↦ by rw [one_mul]; exact F.norm_mono h x⟩ zero_le_one fun a ↦ by
    rw [one_mul]
    exact F.norm_mono h a

theorem down_dense {m n : ℕ} (h : n ≤ m) : DenseRange (F.down h) := by
  refine Dense.mono ?_ (F.dense n)
  rintro _ ⟨a, rfl⟩
  exact ⟨F.read m a, F.down_read h a⟩

namespace AlgebraBounds

variable {F} (B : F.AlgebraBounds)

/-- The multiplication acts on all completed vectors. -/
def mul (n : ℕ) : F.V n →L[ℂ] F.V n →L[ℂ] F.V n :=
  (F.total n).bilinear (F.total n) ((LinearMap.mul ℂ A).compr₂ (F.read n)) (B.mul_bound n)

theorem mul_read (n : ℕ) (x y : A) :
    B.mul n (F.read n x) (F.read n y) = F.read n (x * y) :=
  (F.total n).bilinear_read (F.total n) ((LinearMap.mul ℂ A).compr₂ (F.read n))
    (B.mul_bound n) x y

def derivative (n : ℕ) : F.V n →L[ℂ] F.V n :=
  F.lift n n D.d.toLinearMap (B.d_bound n)

theorem derivative_read (n : ℕ) (x : A) :
    B.derivative n (F.read n x) = F.read n (D.d x) :=
  F.lift_read n n D.d.toLinearMap (B.d_bound n) x

theorem down_mul {m n : ℕ} (h : n ≤ m) (x y : F.V m) :
    F.down h (B.mul m x y) = B.mul n (F.down h x) (F.down h y) := by
  refine (F.dense m).induction_on₂ ?_ ?_ x y
  · exact isClosed_eq
      ((F.down h).continuous.comp (((B.mul m).continuous.comp continuous_fst).clm_apply
        continuous_snd))
      (((B.mul n).continuous.comp ((F.down h).continuous.comp continuous_fst)).clm_apply
        ((F.down h).continuous.comp continuous_snd))
  · intro a c
    rw [B.mul_read, F.down_read, F.down_read, F.down_read, B.mul_read]

theorem down_derivative {m n : ℕ} (h : n ≤ m) (x : F.V m) :
    B.derivative n (F.down h x) = F.down h (B.derivative m x) := by
  refine (F.dense m).induction_on x (isClosed_eq
    ((B.derivative n).continuous.comp (F.down h).continuous)
    ((F.down h).continuous.comp (B.derivative m).continuous)) ?_
  intro a
  rw [F.down_read, B.derivative_read, B.derivative_read, F.down_read]

variable [IsTopologicalAddGroup A]

/-- The multiplication and differential of the absolute level b + N + n. -/
def level (n : ℕ) : CompletedAlgebra D (F.V n) where
  proj := F.proj n
  dense := F.dense n
  mul := B.mul n
  parity := F.lift n n D.parity.toLinearMap (F.parity_bound n)
  d := B.derivative n
  mul_proj := B.mul_read n
  parity_proj := F.lift_read n n D.parity.toLinearMap (F.parity_bound n)
  d_proj := B.derivative_read n
  grade := F.grade n
  spans := F.grade_spans n
  closed := F.grade_closed n
  grade_proj := F.grade_read n
  grade_dense := F.grade_dense n

/-- Graded cdg projection between any two comparable Banach levels. -/
def transition {m n : ℕ} (h : n ≤ m) :
    CoefficientProjection (B.level m).coefficients (B.level n).coefficients where
  coeff := AlgHom.ofLinearMap (A := (B.level m).K) (B := (B.level n).K)
    (F.down h).toLinearMap (F.down_read h 1) (B.down_mul h)
  dense := F.down_dense h
  grade i x hx := F.extend_grade (F.down h)
    (fun a ha ↦ by rw [F.down_read]; exact F.grade_read n i a ha) hx
  chain := B.down_derivative h
  curvature := F.down_read h D.c

theorem transition_projection {m n : ℕ} (h : n ≤ m) (a : A) :
    (B.transition h).coeff ((B.level m).projection.coeff a) =
      (B.level n).projection.coeff a :=
  F.down_read h a

theorem continuous_transition {m n : ℕ} (h : n ≤ m) :
    Continuous (B.transition h).coeff := (F.down h).continuous

end AlgebraBounds
end HomDescent.FormScale
