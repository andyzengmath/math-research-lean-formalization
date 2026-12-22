module

public import HomDescent.ShiftedAlgebra
public import HomDescent.SmoothTensor
public import HomDescent.TensorCompletion

/-!
# The free tensor over a shifted coefficient scale

The coefficient space at relative level n already includes the form shifts.
Using it as a single coefficient block realizes the smooth tensor as the
closure of the algebraic tensor inside the product of Banach tensors.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FormScale

universe u
variable {A : Type u} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {b N : ℕ} (F : FormScale D b N)

/-- The norms of the total coefficient projections define the smooth topology. -/
def Defining : Prop :=
  WithSeminorms (fun n ↦ (normSeminorm ℂ (F.V n)).comp (F.read n))

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev tensor (n : ℕ) : Projective.{u,u,u} (F.V n) E := Projective.completion (F.V n) E

def tensorDown {m n : ℕ} (h : n ≤ m) : (F.tensor E m).X →L[ℂ] (F.tensor E n).X :=
  (F.tensor E m).map (F.tensor E n) (F.down h)

theorem tensorDown_tmul {m n : ℕ} (h : n ≤ m) (v : F.V m) (e : E) :
    F.tensorDown E h ((F.tensor E m).tmul v e) = (F.tensor E n).tmul (F.down h v) e :=
  (F.tensor E m).map_tmul (F.tensor E n) (F.down h) v e

theorem tensorDown_gen {m n : ℕ} (h : n ≤ m) (e : E) :
    F.tensorDown E h ((F.tensor E m).tmul (F.read m 1) e) =
      (F.tensor E n).tmul (F.read n 1) e := by
  rw [F.tensorDown_tmul, F.down_read]

variable [CompleteSpace E]

/-- The total tensor system, with the index shift already included in V. -/
def system : Shifted.{0,u,u,u,u} where
  I := Unit
  B _ := E
  C _ := E
  E _ := F.V
  tensor _ := F.tensor E
  b := 0
  N := 0
  source _ := 0
  target _ := 0
  form _ := 0
  p _ := F.down
  p_self _ := F.down_self
  p_comp _ := F.down_comp
  p_norm _ := F.down_norm

theorem system_index (n : ℕ) : (F.system E).index () n = n := Nat.zero_add n

theorem projections (ht : F.Defining) : (F.system E).DefiningProjections () F.read where
  compatible := F.down_read
  dense := F.dense
  topology := ht

abbrev Smooth := (F.system E).tensorCompletion () F.read

def pureTensor : A →ₗ[ℂ] E →ₗ[ℂ] F.Smooth E := (F.system E).tensorPure () F.read

theorem pure_dense :
    Dense (Submodule.span ℂ (Set.range fun z : A × E ↦ F.pureTensor E z.1 z.2) :
      Set (F.Smooth E)) :=
  (F.system E).tensorPure_dense () F.read

/-- Evaluation at a Banach level in its original tensor coordinates. -/
def eval (n : ℕ) : F.Smooth E →L[ℂ] (F.tensor E n).X :=
  (F.system E).tensorLevel () F.read n

theorem eval_pure (n : ℕ) (a : A) (e : E) :
    F.eval E n (F.pureTensor E a e) = (F.tensor E n).tmul (F.read n a) e := by
  have h : n ≤ (F.system E).index () n := Nat.le_add_left n _
  exact ((F.system E).tensorProject_pure () F.read n (F.tensor E n) (F.down h) a e).trans
    (congrArg (fun v ↦ (F.tensor E n).tmul v e) (F.down_read h a))

theorem eval_eq (n : ℕ) :
    F.eval E ((F.system E).index () n) = (F.system E).tensorEval () F.read n := by
  apply ContinuousLinearMap.ext_on (F.pure_dense E)
  rintro _ ⟨⟨a, e⟩, rfl⟩
  exact F.eval_pure E _ a e

theorem eval_dense (n : ℕ) : DenseRange (F.eval E n) := by
  have h : DenseRange (F.eval E ((F.system E).index () n)) := by
    rw [F.eval_eq]
    exact (F.system E).tensorEval_dense () F.read n (F.dense _)
  rwa [F.system_index] at h

theorem tensorDown_eval {m n : ℕ} (h : n ≤ m) (x : F.Smooth E) :
    F.tensorDown E h (F.eval E m x) = F.eval E n x := by
  have eq : (F.tensorDown E h).comp (F.eval E m) = F.eval E n := by
    apply ContinuousLinearMap.ext_on (F.pure_dense E)
    rintro _ ⟨⟨a, e⟩, rfl⟩
    change F.tensorDown E h (F.eval E m (F.pureTensor E a e)) = F.eval E n (F.pureTensor E a e)
    rw [F.eval_pure, F.tensorDown_tmul, F.down_read, F.eval_pure]
  exact DFunLike.congr_fun eq x

theorem tensorDown_dense {m n : ℕ} (h : n ≤ m) : DenseRange (F.tensorDown E h) := by
  refine Dense.mono ?_ (F.eval_dense E n)
  rintro _ ⟨x, rfl⟩
  exact ⟨F.eval E m x, F.tensorDown_eval E h x⟩

end HomDescent.FormScale
