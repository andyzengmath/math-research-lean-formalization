module

public import GlobalResolutions.BarMatrixCoeffBlock
public import GlobalResolutions.RawOuterFaces

@[expose] public section

/-!
# Edge identities on a mixed matrix block

On a cochain from object b to object a, the outer faces use the identity
of a on the left and the identity of b on the right. The coefficient
twist fixes both projections because they have internal degree zero.
-/

open CategoryTheory
open GlobalResolutions.Raw
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {n : Type*} [DecidableEq n] {l : ℕ}

/-- The identity edge cochain of one summand of the fixed frame. -/
def projectorEdge (X : SSet) (obj : n → Fin (l + 1)) (a : Fin (l + 1)) :
    Cochain X (Matrix n n ℝ) :=
  ⟨fun p _ => if p = 1 then projector obj a else 0⟩

variable [Fintype n] (grade : n → ℤ)

private theorem twist_projector (obj : n → Fin (l + 1)) (a : Fin (l + 1)) (q : ℕ) :
    letI := matrixCoeff ℝ grade
    twist q (projector obj a) = projector obj a := by
  let _ := matrixCoeff ℝ grade
  have hp : projector obj a ∈ Coeff.grade 0 :=
    mem_matrixCoeff_of_shift (projector_mem_shift obj grade a)
  rw [twist_apply q hp, zero_mul, koszul_zero, one_smul]

variable {X : SSet} {obj : n → Fin (l + 1)} {a b : Fin (l + 1)} {V : Cochain X (Matrix n n ℝ)}

section Mixed

variable (h : ∀ (q : ℕ) σ, V.val q σ ∈ matrixBlock obj a b)

include h

theorem projectorEdge_mul :
    letI := matrixCoeff ℝ grade
    projectorEdge X obj a * V = edge * V := by
  let _ := matrixCoeff ℝ grade
  apply Cochain.ext
  intro d σ
  rw [Cochain.mul_val, Cochain.mul_val]
  apply splits_congr
  intro p q hpq
  by_cases hp : p = 1
  · simp only [projectorEdge, edge, ite_eq_left hp, map_one, one_mul]
    rw [twist_projector grade obj a q, projector_mul_of_mem_matrixBlock (h q _)]
  · simp only [projectorEdge, edge, ite_eq_right hp]

theorem mul_projectorEdge :
    letI := matrixCoeff ℝ grade
    V * projectorEdge X obj b = V * edge := by
  let _ := matrixCoeff ℝ grade
  apply Cochain.ext
  intro d σ
  rw [Cochain.mul_val, Cochain.mul_val]
  apply splits_congr
  intro p q hpq
  by_cases hq : q = 1
  · simp only [projectorEdge, edge, ite_eq_left hq, mul_one]
    rw [← twist_projector grade obj b q, ← map_mul, mul_projector_of_mem_matrixBlock (h p _)]
  · simp only [projectorEdge, edge, ite_eq_right hq]

/-- Equation (9.7) with both edge corrections in their own object blocks. -/
theorem full_twisted_matrixBlock {m : ℤ} (W U : Cochain X (Matrix n n ℝ)) :
    letI := matrixCoeff ℝ grade
    V ∈ GlobalResolutions.Raw.grade X (Matrix n n ℝ) m →
      full V + W * V - koszul m • (V * U) =
        differential V + (projectorEdge X obj a + W) * V -
          koszul m • (V * (projectorEdge X obj b + U)) := by
  let _ := matrixCoeff ℝ grade
  intro hv
  rw [full_twisted hv W U]
  simp only [add_mul, mul_add, projectorEdge_mul grade h, mul_projectorEdge grade h]

end Mixed

theorem projectorEdge_flat (X : SSet) (obj : n → Fin (l + 1)) (a : Fin (l + 1)) :
    letI := matrixCoeff ℝ grade
    differential (projectorEdge X obj a) + projectorEdge X obj a * projectorEdge X obj a = 0 := by
  let _ := matrixCoeff ℝ grade
  have he (p : ℕ) (σ : X _⦋p⦌) :
      (projectorEdge X obj a).val p σ ∈ matrixBlock obj a a := by
    simp only [projectorEdge]
    split
    · exact projector_mem_matrixBlock obj a
    · exact Submodule.zero_mem _
  rw [projectorEdge_mul grade he]
  apply Cochain.ext
  intro d σ
  cases d with
  | zero => simp [Cochain.mul_val, edge]
  | succ p =>
    rw [Cochain.add_val, differential_succ, edge_mul]
    by_cases hp : p = 1
    · subst p
      simp [projectorEdge, Prism.innerCochain, Prism.inner, Prism.cochainProduct]
    · simp [projectorEdge, hp, Prism.innerCochain, Prism.inner, Prism.cochainProduct]

/-- The curvature of one object in the ambient frame after adjoining its identity edge. -/
theorem add_projectorEdge_curvature (h : ∀ (q : ℕ) σ, V.val q σ ∈ matrixBlock obj a a) :
    letI := matrixCoeff ℝ grade
    V ∈ GlobalResolutions.Raw.grade X (Matrix n n ℝ) 1 →
      differential (projectorEdge X obj a + V) +
        (projectorEdge X obj a + V) * (projectorEdge X obj a + V) = full V + V * V := by
  let _ := matrixCoeff ℝ grade
  intro hv
  rw [map_add, full_eq hv, add_mul, mul_add, mul_add,
    projectorEdge_mul grade h, mul_projectorEdge grade h,
    eq_neg_of_add_eq_zero_left (projectorEdge_flat grade X obj a), koszul_one, neg_zsmul, one_smul]
  abel

end GlobalResolutions.Kernel.Bar
