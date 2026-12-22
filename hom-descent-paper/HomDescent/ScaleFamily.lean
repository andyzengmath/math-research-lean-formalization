module

public import HomDescent.ScaleConnection
public import HomDescent.ScaleReconstruction
public import HomDescent.ScaleTopology
public import HomDescent.LimitRealization
public import HomDescent.BalancedProjection

/-!
# Hom complexes of free modules from smooth coefficient data

Fix a single coefficient algebra and a single family of seminorms for all
pairs. At each level the Banach cochains are the bounded generator blocks.
Smooth cochains are compatible tuples of these blocks. Faithful evaluation
identifies every degree with all continuous graded module maps.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FormScale

universe u
variable {A : Type u} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {b N : ℕ}

/-- Assumption 2.1 in the original seminorms and the associated grade completions. -/
structure Estimates (F : FormScale D b N) where
  topology : WithSeminorms (fun z : Fin (N + 1) × ℕ ↦
    (F.p z.1.val z.2).comp (F.part z.1.val).toLinearMap)
  bounds : F.AlgebraBounds
  operators : F.Parametrix
  smoothers : F.Smoothers

/-- A curved graded-free module with finitely many Banach fibers. -/
structure FreeObject (F : FormScale D b N) where
  I : Type u
  [finite : Fintype I]
  [dec : DecidableEq I]
  B : I → Type u
  [group : ∀ i, NormedAddCommGroup (B i)]
  [space : ∀ i, NormedSpace ℂ (B i)]
  [complete : ∀ i, CompleteSpace (B i)]
  degree : I → ℤ
  data : F.Free (∀ s, B s) (Fibers.byDegree B degree)

attribute [instance] FreeObject.finite FreeObject.dec FreeObject.group
  FreeObject.space FreeObject.complete

variable {F : FormScale D b N}

namespace FreeObject

variable (U V : F.FreeObject)

abbrev fiber := ∀ s, U.B s

abbrev smoothSpace := F.Smooth U.fiber

abbrev atLevel (n : ℕ) := (F.tensor U.fiber n).X

abbrev pairFibers : Fibers.{u,u,u,u} where
  I := U.I
  J := V.I
  a := U.degree
  h := V.degree
  B := U.B
  C := V.B

end FreeObject

namespace Estimates

variable (H : F.Estimates) (U V : F.FreeObject)

include H in
theorem defining : F.Defining := F.defining_of_withSeminorms H.topology

abbrev pair : F.Pair (U.pairFibers V) where
  defining := H.defining
  bounds := H.bounds
  src := U.data
  tgt := V.data

variable [IsTopologicalAddGroup A]

/-- The operator tower of the pair over the common coefficient scale. -/
abbrev freeTower : FreeTower.{u,u,u,u,u,u,u,u,u,u,u,u} :=
  (H.pair U V).freeTower H.operators H.smoothers

/-- The two projections into the spaces used by this particular tower. -/
def sourceExtension (n : ℕ) :
    GradedExtension (H.bounds.level n).projection.coeff U.data.X
      ((H.freeTower U V).L.src n) :=
  (U.data.balanced H.defining H.bounds n).gradedExtension

def targetExtension (n : ℕ) :
    GradedExtension (H.bounds.level n).projection.coeff V.data.X
      ((H.freeTower U V).L.tgt n) :=
  (V.data.balanced H.defining H.bounds n).gradedExtension

theorem source_vector (n : ℕ) :
    (H.sourceExtension U V n).vector = F.eval U.fiber n :=
  U.data.vector_eq H.defining H.bounds n

theorem target_vector (n : ℕ) :
    (H.targetExtension U V n).vector = F.eval V.fiber n :=
  V.data.vector_eq H.defining H.bounds n

theorem source_chain (n : ℕ) (z : U.smoothSpace) :
    ((H.freeTower U V).L.src n).d ((H.sourceExtension U V n).vector z) =
      (H.sourceExtension U V n).vector (U.data.X.d z) :=
  (U.data.balanced H.defining H.bounds n).vector_chain z

theorem target_chain (n : ℕ) (z : V.smoothSpace) :
    ((H.freeTower U V).L.tgt n).d ((H.targetExtension U V n).vector z) =
      (H.targetExtension U V n).vector (V.data.X.d z) :=
  (V.data.balanced H.defining H.bounds n).vector_chain z

/-- Smooth and completed source and target vectors for the same pair. -/
def readings : (H.freeTower U V).ModuleReadings U.data.X V.data.X where
  coeff n := (H.bounds.level n).projection
  src := H.sourceExtension U V
  tgt := H.targetExtension U V
  src_chain := H.source_chain U V
  tgt_chain := H.target_chain U V
  src_compat n z := by
    rw [H.source_vector, H.source_vector]
    exact F.tensorDown_eval U.fiber (Nat.le_succ n) z
  tgt_compat n z := by
    rw [H.target_vector, H.target_vector]
    exact F.tensorDown_eval V.fiber (Nat.le_succ n) z
  embedding := by
    simp_rw [H.target_vector]
    exact F.eval_embedding V.fiber
  realize y hy := by
    obtain ⟨z, hz⟩ := F.eval_realize V.fiber y hy
    exact ⟨z, fun n ↦ (DFunLike.congr_fun (H.target_vector U V n) z).trans (hz n)⟩
  reflect i y h := by
    apply V.data.reflect H.defining H.bounds i y
    intro n
    rw [← H.target_vector U V]
    exact h n

/-- Assemble the inverse-limit realization for a family of modules.
This uses only the projections and the reconstruction of compatible vectors. -/
def limitCoordinates {Obj : Type*} {M : Obj → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] [∀ i, TopologicalSpace (M i)]
    [∀ i, IsTopologicalAddGroup (M i)] [∀ i, ContinuousConstSMul ℂ (M i)]
    (X : ∀ i, Curved.Connection D (M i)) (curved : ∀ i, (X i).IsCurved)
    (T : Obj → Obj → FreeTower) (R : ∀ i j, (T i j).ModuleReadings (X i) (X j)) :
    HomCoordinates Obj D where
  Space := M
  conn := X
  curved := curved
  E i j := (T i j).tower.limit
  cochain i j := (T i j).tower.limitC
  spans i j := (T i j).L.differential.limit_spans
  eval i j := (R i j).vectors.operator
  faithful i j := (R i j).faithful
  grade_range i j := (R i j).grade_range
  eval_d {i j d x} := (R i j).eval_d (i := d) (x := x)

/-- The smooth Hom topology is the topology of all projected generator blocks. -/
def smooth : HomCoordinates F.FreeObject D :=
  limitCoordinates (M := fun U : F.FreeObject ↦ U.smoothSpace)
    (fun U ↦ U.data.X) (fun U ↦ U.data.curved)
    (fun U V ↦ H.freeTower U V) (fun U V ↦ H.readings U V)

theorem level_range (n : ℕ) (i : ℤ) :
    (((H.freeTower U V).tower.C n).grade i).map ((H.freeTower U V).operator n) =
      (U.data.conn H.defining H.bounds n).hom (V.data.conn H.defining H.bounds n) i :=
  (H.freeTower U V).operator_range n i

theorem level_d (n : ℕ) (i : ℤ) (x : (H.freeTower U V).tower.X n)
    (hx : x ∈ ((H.freeTower U V).tower.C n).grade i) :
    (H.freeTower U V).operator n (((H.freeTower U V).tower.C n).d x) =
      (U.data.conn H.defining H.bounds n).homD (V.data.conn H.defining H.bounds n) i
        ((H.freeTower U V).operator n x) :=
  (H.freeTower U V).operator_d n i x hx

/-- The full Banach Hom at relative level n. -/
def completed (n : ℕ) : HomCoordinates F.FreeObject (H.bounds.level n).coefficients where
  Space U := U.atLevel n
  conn U := U.data.conn H.defining H.bounds n
  curved U := U.data.conn_curved H.defining H.bounds n
  E U V := (H.freeTower U V).tower.X n
  cochain U V := (H.freeTower U V).tower.C n
  spans U V := (H.freeTower U V).level_spans n
  eval U V := (H.freeTower U V).operator n
  faithful U V := (H.freeTower U V).operator_injective n
  grade_range U V := H.level_range U V n
  eval_d {U V i x} := H.level_d U V n i x

/-- Balanced scalar extension, simultaneously for every free object. -/
def extension (n : ℕ) : BalancedFamily H.smooth (H.completed n) where
  toCoefficientProjection := (H.bounds.level n).projection
  obj U := (U.data.balanced H.defining H.bounds n).gradedExtension
  vector_chain U := (U.data.balanced H.defining H.bounds n).vector_chain

/-- The balanced extension of an operator is its indicated tower coordinate. -/
theorem change_eq (n : ℕ) (x : H.smooth.E U V) :
    (H.extension n).change U V x = (H.freeTower U V).tower.eval n x := by
  apply (H.extension n).ext
  intro z
  rw [(H.extension n).eval_change]
  exact (H.readings U V).operator_eval x n z

theorem continuous_change (n : ℕ) : Continuous ((H.extension n).change U V) := by
  have eq : ⇑((H.extension n).change U V) = ⇑((H.freeTower U V).tower.eval n) :=
    funext (H.change_eq U V n)
  rw [eq]
  exact ((H.freeTower U V).tower.eval n).continuous

/-- In completed coordinates the regrouped blocks are the actual generator values. -/
theorem completed_generator (n : ℕ) (x : (H.completed n).E U V) (v : U.fiber) :
    (H.completed n).eval U V x ((F.tensor U.fiber n).tmul (F.read n 1) v) =
      F.regroup (U.pairFibers V) n x v :=
  (H.freeTower U V).operator_generator n x v

/-- The product topology on the limit is the one given by all projected
generator readings. The formula holds for inhomogeneous cochains as well. -/
theorem smooth_generator (n : ℕ) (x : H.smooth.E U V) (v : U.fiber) :
    F.eval V.fiber n (H.smooth.eval U V x (F.pureTensor U.fiber 1 v)) =
      F.regroup (U.pairFibers V) n ((H.freeTower U V).tower.eval n x) v := by
  have h := (H.extension n).eval_change (U := U) (V := V) x (F.pureTensor U.fiber 1 v)
  change (H.completed n).eval U V ((H.extension n).change U V x)
    ((U.data.balanced H.defining H.bounds n).vector (F.pureTensor U.fiber 1 v)) =
    (V.data.balanced H.defining H.bounds n).vector
      (H.smooth.eval U V x (F.pureTensor U.fiber 1 v)) at h
  erw [U.data.vector_pure, V.data.vector_eq, H.completed_generator, H.change_eq] at h
  exact h.symm

end Estimates
end HomDescent.FormScale
