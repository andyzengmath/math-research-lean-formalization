module

public import HomDescent.Projected
public import HomDescent.SignedCompatibility
public import HomDescent.SignedDegree

/-!
# Deriving the Hom action from the two generator components

The source formula is an equality of continuous operators on the tensor
containing the source generator. The Hom input is arbitrary throughout.
-/

@[expose] public section

noncomputable section
namespace HomDescent.Component

universe ui us ux ua ub ud

variable {B : Blocks.{ui,us,ux}} {P : Factors B} {L : B.ModuleLevels}
  {G : Tower.Coordinates.{ua,ub,ud,ux} L.differential.tower} {R : G.Regularizer}
variable {A : GeneratorCoordinates P L G R} {k : ℕ} (F : Component A k)

/-- The two insertion orders contribute to the same column. -/
def columns : B.Columns k where
  col := F.col
  form := F.col_form
  degree := F.col_degree
  compat := F.col_compat

def matrix : B.Matrix k := F.columns.matrix

theorem matrix_op (n) (x : B.X n) :
    F.matrix.op n x = ∑ i, F.col n i (x i) :=
  F.columns.matrix_op n x

/-- The signed extension of the Hom input acts on every source tensor.
Density is applied on `F.W n`, with the operator `u` held fixed. -/
theorem source_on_tensor (n d) (u : B.grade n d) (z : (F.W n).X) :
    (L.coord n d u).val (F.realize n z) =
      (-1 : ℂ) ^ (d * (k : ℤ)) • A.out n ((∑ i, F.onSource n i (u.val i)) z) := by
  have h : (L.coord n d u).val.comp (F.realize n) =
      (-1 : ℂ) ^ (d * (k : ℤ)) •
        (A.out n).toContinuousLinearMap.comp (∑ i, F.onSource n i (u.val i)) := by
    apply (F.W n).hom_ext
    intro w b
    have sum : (∑ i, F.onSource n i (u.val i)) ((F.W n).tmul w b) =
        (G.tensor n).map (G.tensor n) (A.mul n (F.project n w)) (blocksOp L G n u.val b) := by
      rw [sum_apply, A.regroup_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ F.onSource_tmul n i (u.val i) w b
    change (L.coord n d u).val (F.realize n ((F.W n).tmul w b)) =
      (-1 : ℂ) ^ (d * (k : ℤ)) • A.out n ((∑ i, F.onSource n i (u.val i)) ((F.W n).tmul w b))
    rw [F.realize_tmul, (L.coord n d u).property.2 _ _ (F.asCoeff_grade n w),
      ← A.evaluate, sum, F.act]
  exact DFunLike.congr_fun h z

/-- The form-`k` source term, including both signs. In degree `d` each
contributing column has degree `d` and every other input block vanishes. -/
theorem source_sum (n d) (u : B.grade n d) (b : G.B) :
    (∑ i, sourceSign (B.degree i) k • A.out n (F.onSource n i (u.val i) (F.source n b))) =
      (-1 : ℂ) ^ d • (L.coord n d u).val (F.input n b) := by
  rw [input, ContinuousLinearMap.comp_apply, F.source_on_tensor, sum_apply, map_sum,
    smul_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : B.degree i = d
  · rw [hi]
    rfl
  · rw [u.property i hi]
    simp only [onSource, map_zero, ContinuousLinearMap.comp_apply, zero_apply, smul_zero]

/-- The signed columns give the actual projected action of the connection. -/
theorem generator (n d) (u : B.grade n d) (b : G.B) :
    A.out n (blocksOp L G n (B.down (Nat.le_add_right n k) (F.matrix.op n u.val)) b) =
      F.output n ((L.coord n d u).val (A.gen n b)) -
        (-1 : ℂ) ^ d • (L.coord n d u).val (F.input n b) := by
  have drop (x : B.X (n + k)) :
      blocksOp L G n (B.down (Nat.le_add_right n k) x) b =
        (G.tensor (n + k)).map (G.tensor n) (G.drop n k) (blocksOp L G (n + k) x b) :=
    G.op_down n k x b
  have term (i : B.I) :
      A.out n ((G.tensor (n + k)).map (G.tensor n) (G.drop n k)
        (blocksOp L G (n + k) (F.col n i (u.val i)) b)) =
      A.out n (F.targetAt n ((A.expanded n i).map (G.tensor n) (A.embed n i)
        (A.expand n i (u.val i) b))) -
      sourceSign (B.degree i) k • A.out n (F.onSource n i (u.val i) (F.source n b)) := by
    rw [F.op_col, map_sub, map_smul, map_smul, F.target_down, map_sub, map_smul]
    rfl
  rw [drop, F.matrix_op, map_sum, sum_apply, map_sum, map_sum]
  simp only [term, Finset.sum_sub_distrib, F.source_sum]
  rw [← A.evaluate, F.output_out, A.regroup_apply, map_sum, map_sum]

end HomDescent.Component
