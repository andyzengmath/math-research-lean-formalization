module

public import HomDescent.BlockCoordinates
public import HomDescent.ScaleTensor
public import HomDescent.TensorAction
public import HomDescent.TensorBaseChange

/-!
# Completed free modules on the coefficient scale

Apply balanced extension to the smooth free connection. The resulting
vector projection is evaluation on the smooth tensor. Thus the tensor
transitions intertwine the connections on a dense image and hence on
all vectors. A graded regrouping then supplies the Hom coordinates.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FormScale

universe u
variable {A : Type u} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {b N : ℕ} (F : FormScale D b N)
  (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The smooth free module with the regular action and the graded tensor topology. -/
structure Free (gr : ℤ → Submodule ℂ E) where
  X : Curved.Connection D (F.Smooth E)
  curved : X.IsCurved
  regular : ∀ a c e, X.act a (F.pureTensor E c e) = F.pureTensor E (a * c) e
  grades : ∀ r, X.grade r = (Submodule.span ℂ
    {x : F.Smooth E | ∃ i j : ℤ, i + j = r ∧ ∃ a ∈ D.grade i,
      ∃ e ∈ gr j, x = F.pureTensor E a e}).topologicalClosure

namespace Free

variable {F E} {gr : ℤ → Submodule ℂ E} (M : F.Free E gr) [IsTopologicalAddGroup A]

section Level

variable (ht : F.Defining) (B : F.AlgebraBounds)

/-- The Banach tensor realizes balanced extension of the smooth module. -/
def balanced (n : ℕ) :=
  (F.projections E ht).freeModel (B.level n).equiv (F.tensor E n) (B.mul n)
    (B.level n).mul_eq (B.level n).projection (B.level n).continuous_projection
    M.X gr M.regular M.grades

def conn (n : ℕ) : Curved.Connection (B.level n).coefficients (F.tensor E n).X :=
  (M.balanced ht B n).connection

theorem conn_curved (n : ℕ) : (M.conn ht B n).IsCurved :=
  (M.balanced ht B n).connection_curved M.curved

theorem vector_pure (n : ℕ) (a : A) (e : E) :
    (M.balanced ht B n).vector (F.pureTensor E a e) = (F.tensor E n).tmul (F.read n a) e :=
  (F.projections E ht).freeModel_pure (B.level n).equiv (F.tensor E n) (B.mul n)
    (B.level n).mul_eq (B.level n).projection (B.level n).continuous_projection
    M.X gr M.regular M.grades a e

theorem vector_eq (n : ℕ) : (M.balanced ht B n).vector = F.eval E n := by
  apply ContinuousLinearMap.ext_on (F.pure_dense E)
  rintro _ ⟨⟨a, e⟩, rfl⟩
  exact (M.vector_pure ht B n a e).trans (F.eval_pure E n a e).symm

theorem vector_tensorEval (n : ℕ) :
    (M.balanced ht B ((F.system E).index () n)).vector =
      (F.system E).tensorEval () F.read n :=
  (M.vector_eq ht B _).trans (F.eval_eq E n)

theorem eval_chain (n : ℕ) (x : F.Smooth E) :
    (M.conn ht B n).d (F.eval E n x) = F.eval E n (M.X.d x) := by
  rw [← M.vector_eq ht B n]
  exact (M.balanced ht B n).vector_chain x

/-- The completed action is left multiplication on the coefficient factor. -/
theorem act_tmul (n : ℕ) (a : (B.level n).K) (v : F.V n) (e : E) :
    (M.conn ht B n).act a ((F.tensor E n).tmul v e) =
      (F.tensor E n).tmul (B.mul n ((B.level n).equiv a) v) e :=
  (F.tensor E n).map_tmul (F.tensor E n) (B.mul n ((B.level n).equiv a)) v e

theorem grade_closed (n : ℕ) (r : ℤ) : IsClosed ((M.conn ht B n).grade r : Set (F.tensor E n).X) :=
  (M.balanced ht B n).grade_closed r

theorem grade_piece (n : ℕ) (r : ℤ) :
    (M.conn ht B n).grade r = (F.tensor E n).piece
      (fun a e ↦ ∃ i j, a ∈ F.grade n i ∧ e ∈ gr j ∧ i + j = r) := by
  change (Submodule.span ℂ
    {x : (F.tensor E n).X | ∃ i j : ℤ, i + j = r ∧ ∃ a ∈ F.grade n i,
      ∃ e ∈ gr j, x = (F.tensor E n).tmul a e}).topologicalClosure = _
  rw [Projective.piece]
  apply congrArg (fun s : Set (F.tensor E n).X ↦ (Submodule.span ℂ s).topologicalClosure)
  ext x
  constructor
  · rintro ⟨i, j, hij, a, ha, e, he, rfl⟩
    exact ⟨a, e, ⟨i, j, ha, he, hij⟩, rfl⟩
  · rintro ⟨a, e, ⟨i, j, ha, he, hij⟩, rfl⟩
    exact ⟨i, j, hij, a, ha, e, he, rfl⟩

/-- The chain identity descends from the same smooth differential at both levels. -/
theorem down_chain {m n : ℕ} (h : n ≤ m) (x : (F.tensor E m).X) :
    (M.conn ht B n).d (F.tensorDown E h x) = F.tensorDown E h ((M.conn ht B m).d x) := by
  refine (F.eval_dense E m).induction_on x (isClosed_eq
    ((M.conn ht B n).d.continuous.comp (F.tensorDown E h).continuous)
    ((F.tensorDown E h).continuous.comp (M.conn ht B m).d.continuous)) ?_
  intro z
  rw [F.tensorDown_eval, M.eval_chain, M.eval_chain, F.tensorDown_eval]

theorem down_act {m n : ℕ} (h : n ≤ m) (a : (B.level m).K) (x : (F.tensor E m).X) :
    F.tensorDown E h ((M.conn ht B m).act a x) =
      (M.conn ht B n).act ((B.transition h).coeff a) (F.tensorDown E h x) := by
  have eq : (F.tensorDown E h).comp ((M.conn ht B m).act a) =
      ((M.conn ht B n).act ((B.transition h).coeff a)).comp (F.tensorDown E h) := by
    apply (F.tensor E m).hom_ext
    intro v e
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, M.act_tmul,
      F.tensorDown_tmul, F.tensorDown_tmul, M.act_tmul]
    exact congrArg (fun w ↦ (F.tensor E n).tmul w e) (B.down_mul h ((B.level m).equiv a) v)
  exact DFunLike.congr_fun eq x

end Level

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {gr' : ℤ → Submodule ℂ H} (Q : F.Free H gr') (ht : F.Defining) (B : F.AlgebraBounds)

/-- Restriction to the generators of the completed source. -/
def generatorData (n : ℕ) :
    Curved.GeneratorData (F.tensor E n) (M.conn ht B n) (Q.conn ht B n) where
  e := (B.level n).equiv
  fiber := gr
  regular a c e := M.act_tmul ht B n a ((B.level n).equiv c) e
  source_grade _ := rfl
  target_closed := Q.grade_closed ht B n
  action := ((F.tensor H n).mapL (F.tensor H n)).comp (B.mul n)
  action_eq _ := rfl

theorem maps_iff (n : ℕ) (k : ℤ) (f : E →L[ℂ] (F.tensor H n).X) :
    f ∈ (M.generatorData Q ht B n).maps k ↔ ∀ i e, e ∈ gr i →
      f e ∈ (F.tensor H n).piece
        (fun a c ↦ ∃ q j, a ∈ F.grade n q ∧ c ∈ gr' j ∧ q + j = i + k) := by
  change (∀ i e, e ∈ gr i → f e ∈ (Q.conn ht B n).grade (i + k)) ↔ _
  simp_rw [Q.grade_piece]

/-- A graded regrouping commuting with coefficient transitions supplies
the free module levels and the graded Hom isomorphisms. -/
def blockCoordinates {R : Blocks}
    (op : ∀ n, R.X n ≃L[ℂ] (E →L[ℂ] (F.tensor H n).X))
    (grade : ∀ n k x, op n x ∈ (M.generatorData Q ht B n).maps k ↔ x ∈ R.grade n k)
    (op_down : ∀ {m n} (h : n ≤ m) x e,
      op n (R.down h x) e = F.tensorDown H h (op m x e)) : R.BlockCoordinates where
  K n := (B.level n).K
  coeff n := (B.level n).coefficients
  E := E
  V := F.V
  P := F.tensor E
  L n := (F.tensor H n).X
  X := M.conn ht B
  Y := Q.conn ht B
  curved_src := M.conn_curved ht B
  curved_tgt := Q.conn_curved ht B
  data := M.generatorData Q ht B
  op := op
  grade := grade
  transition := B.transition
  p := F.tensorDown E
  q := F.tensorDown H
  dense := F.tensorDown_dense E
  p_chain := M.down_chain ht B
  q_chain := Q.down_chain ht B
  p_gen := F.tensorDown_gen E
  p_act := M.down_act ht B
  q_act := Q.down_act ht B
  op_down := op_down

end Free
end HomDescent.FormScale
