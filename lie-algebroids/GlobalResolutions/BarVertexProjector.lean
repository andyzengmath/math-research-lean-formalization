module

public import GlobalResolutions.BarActualValues
public import GlobalResolutions.Degeneracy

@[expose] public section

/-!
# Identity morphisms in a graded family frame

The morphism identity lives at the vertices. On a block of the graded
matrix algebra, the target projection acts on the left and the source
projection acts on the right. These projections have degree zero.
-/

open CategoryTheory
open GlobalResolutions.Raw
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {n : Type*} [DecidableEq n] {l : ℕ}

/-- The morphism identity on a single object of a common frame. -/
def projectorVertex (X : SSet) (obj : n → Fin (l + 1)) (a : Fin (l + 1)) :
    Cochain X (Matrix n n ℝ) :=
  ⟨fun p _ => if p = 0 then projector obj a else 0⟩

variable [Fintype n] (grade : n → ℤ)

theorem projectorVertex_singleton (X : SSet) (obj : n → Fin 1) (a : Fin 1) :
    projectorVertex X obj a = 1 := by
  apply Cochain.ext
  intro p σ
  cases p with
  | zero => exact projector_singleton obj a
  | succ p => rfl

theorem projectorVertex_normalized (X : SSet) (obj : n → Fin (l + 1)) (a : Fin (l + 1)) :
    (projectorVertex X obj a).Normalized :=
  fun _ _ _ => rfl

theorem projectorVertex_grade (X : SSet) (obj : n → Fin (l + 1)) (a : Fin (l + 1)) :
    letI := matrixCoeff ℝ grade
    projectorVertex X obj a ∈ Raw.grade X (Matrix n n ℝ) 0 := by
  let _ := matrixCoeff ℝ grade
  intro p σ
  cases p with
  | zero =>
    rw [Nat.cast_zero, sub_zero]
    exact mem_matrixCoeff_of_shift (projector_mem_shift obj grade a)
  | succ p => exact (Coeff.grade _).zero_mem

variable {X : SSet} {obj : n → Fin (l + 1)} {a b : Fin (l + 1)} {V : Cochain X (Matrix n n ℝ)}

section Mixed

variable (h : ∀ (q : ℕ) σ, V.val q σ ∈ matrixBlock obj a b)

include h

theorem projectorVertex_mul :
    letI := matrixCoeff ℝ grade
    projectorVertex X obj a * V = V := by
  let _ := matrixCoeff ℝ grade
  refine Eq.trans ?_ (Cochain.unit_mul V)
  apply Cochain.ext
  intro d σ
  rw [Cochain.mul_val, Cochain.mul_val]
  apply splits_congr
  intro p q hpq
  cases p with
  | zero =>
    have hp : projector obj a ∈ Coeff.grade 0 :=
      mem_matrixCoeff_of_shift (projector_mem_shift obj grade a)
    simp only [projectorVertex, ite_true, Cochain.one_val_zero, map_one, one_mul]
    rw [twist_apply q hp, zero_mul, koszul_zero, one_smul,
      projector_mul_of_mem_matrixBlock (h q _)]
  | succ p => rfl

theorem mul_projectorVertex :
    letI := matrixCoeff ℝ grade
    V * projectorVertex X obj b = V := by
  let _ := matrixCoeff ℝ grade
  refine Eq.trans ?_ (Cochain.mul_unit V)
  apply Cochain.ext
  intro d σ
  rw [Cochain.mul_val, Cochain.mul_val]
  apply splits_congr
  intro p q hpq
  cases q with
  | zero =>
    simp only [projectorVertex, ite_true, Cochain.one_val_zero, twist_zero, mul_one]
    rw [mul_projector_of_mem_matrixBlock (h p _)]
  | succ q => rfl

end Mixed

theorem projectorVertex_idem (X : SSet) (obj : n → Fin (l + 1)) (a : Fin (l + 1)) :
    letI := matrixCoeff ℝ grade
    projectorVertex X obj a * projectorVertex X obj a = projectorVertex X obj a := by
  let _ := matrixCoeff ℝ grade
  apply projectorVertex_mul grade (b := a)
  intro p σ
  cases p with
  | zero => exact projector_mem_matrixBlock obj a
  | succ p => exact Submodule.zero_mem _

/-- The vertex projection is closed for any twisting supported on the same object. -/
theorem projectorVertex_closed :
    letI := matrixCoeff ℝ grade
    ∀ (W : TwistedPrism.Twisting (Raw.algebra X (Matrix n n ℝ))),
      (∀ (q : ℕ) σ, W.r.val q σ ∈ matrixBlock obj a a) →
      (Raw.algebra X (Matrix n n ℝ)).D W W 0 (projectorVertex X obj a) = 0 := by
  let _ := matrixCoeff ℝ grade
  intro W h
  have hd : Raw.differential (projectorVertex X obj a) = 0 := by
    apply Cochain.ext
    intro p σ
    match p with
    | 0 => rfl
    | 1 => rfl
    | p + 2 => simp [projectorVertex, Prism.innerCochain, Prism.inner]
  change Raw.differential (projectorVertex X obj a) + W.r * projectorVertex X obj a -
    koszul 0 • (projectorVertex X obj a * W.r) = 0
  rw [hd, mul_projectorVertex grade h, projectorVertex_mul grade h, koszul_zero,
    one_smul, zero_add, sub_self]

end GlobalResolutions.Kernel.Bar
