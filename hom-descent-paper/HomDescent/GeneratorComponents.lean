module

public import HomDescent.LiftedProducts
public import HomDescent.ScaleModule

/-!
# Reading the form components of a free connection

The form-k coordinate at relative level n + k has coefficient index b + N + n.
Project the differential of each unit generator at this higher level. The
resulting components commute with the transitions, and their projections
to level n sum to the original differential there.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FormScale

universe u
variable {A : Type u} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {b N : ℕ} (F : FormScale D b N)

/-- The common unshifted coefficient index for connection entries of all degrees. -/
abbrev raw (k : Fin (N + 1)) (n : ℕ) := F.fiber k.val (b + N + n)

theorem raw_index (k : Fin (N + 1)) (n : ℕ) : F.index (n + k.val) k.val = b + N + n := by
  unfold index
  omega

abbrev rawStep (k : Fin (N + 1)) (n : ℕ) : (F.raw k (n + 1)).E →L[ℂ] (F.raw k n).E :=
  F.restrict k.val (Nat.add_le_add_left (Nat.le_succ n) (b + N))

theorem rawStep_read (k : Fin (N + 1)) (n : ℕ) (a : A) :
    F.rawStep k n ((F.raw k (n + 1)).read a) = (F.raw k n).read a :=
  F.restrict_read k.val (Nat.add_le_add_left (Nat.le_succ n) (b + N)) a

/-- Insert the coefficient into the form-k axis at the chosen level. -/
def rawIn (k : Fin (N + 1)) (n : ℕ) : (F.raw k n).E →L[ℂ] F.V n :=
  F.insert n k.val (b + N + n) (by unfold index; omega)

theorem rawIn_read (k : Fin (N + 1)) (n : ℕ) (a : A) :
    F.rawIn k n ((F.raw k n).read a) = F.read n (F.part k.val a) :=
  F.insert_read n k.val (b + N + n) (by unfold index; omega) a

theorem rawIn_grade (k : Fin (N + 1)) (n : ℕ) (v : (F.raw k n).E) :
    F.rawIn k n v ∈ F.grade n k.val :=
  F.insert_grade n k.val (b + N + n) (by unfold index; omega) v

/-- Read the form-k axis where its shifted index equals the common index. -/
def rawOut (k : Fin (N + 1)) (n : ℕ) : F.V (n + k.val) →L[ℂ] (F.raw k n).E :=
  (F.restrict k.val (F.raw_index k n).ge).comp (ContinuousLinearMap.proj k)

theorem rawOut_apply (k : Fin (N + 1)) (n : ℕ) (v : F.V (n + k.val)) :
    F.rawOut k n v = F.restrict k.val (F.raw_index k n).ge (v k) := rfl

theorem rawOut_read (k : Fin (N + 1)) (n : ℕ) (a : A) :
    F.rawOut k n (F.read (n + k.val) a) = (F.raw k n).read a := by
  rw [F.rawOut_apply, F.read_apply, F.restrict_read]

theorem rawOut_zero (k : Fin (N + 1)) (n : ℕ) {i : ℤ} {v : F.V (n + k.val)}
    (hv : v ∈ F.grade (n + k.val) i) (hi : (k.val : ℤ) ≠ i) : F.rawOut k n v = 0 := by
  rw [F.rawOut_apply, hv k hi, map_zero]

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev rawTensor (k : Fin (N + 1)) (n : ℕ) := Projective.completion (F.raw k n).E E

/-- On tensors of total degree r, only fiber degree r − k contributes. -/
theorem rawOut_piece (k : Fin (N + 1)) (n : ℕ) (gr : ℤ → Submodule ℂ E) (r : ℤ)
    {z : (F.tensor E (n + k.val)).X}
    (hz : z ∈ (F.tensor E (n + k.val)).piece
      (fun a e ↦ ∃ i j, a ∈ F.grade (n + k.val) i ∧ e ∈ gr j ∧ i + j = r)) :
    (F.tensor E (n + k.val)).map (F.rawTensor E k n) (F.rawOut k n) z ∈
      (F.rawTensor E k n).piece (fun _ e ↦ e ∈ gr (r - k.val)) := by
  let S := (F.rawTensor E k n).piece (fun _ e ↦ e ∈ gr (r - k.val))
  let p := (F.tensor E (n + k.val)).map (F.rawTensor E k n) (F.rawOut k n)
  let W := S.comap p.toLinearMap
  have closed : IsClosed (W : Set (F.tensor E (n + k.val)).X) :=
    (Submodule.isClosed_topologicalClosure _).preimage p.continuous
  suffices h : (F.tensor E (n + k.val)).piece
      (fun a e ↦ ∃ i j, a ∈ F.grade (n + k.val) i ∧ e ∈ gr j ∧ i + j = r) ≤ W from h hz
  apply Submodule.topologicalClosure_minimal _ _ closed
  apply Submodule.span_le.mpr
  rintro _ ⟨a, e, ⟨i, j, ha, he, hij⟩, rfl⟩
  change (F.tensor E (n + k.val)).map (F.rawTensor E k n) (F.rawOut k n)
    ((F.tensor E (n + k.val)).tmul a e) ∈ S
  rw [Projective.map_tmul]
  by_cases hi : (k.val : ℤ) = i
  · have h : e ∈ gr (r - k.val) := by rwa [show r - (k.val : ℤ) = j by omega]
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨F.rawOut k n a, e, h, rfl⟩)
  · rw [F.rawOut_zero k n ha hi, map_zero, zero_apply]
    exact S.zero_mem

variable [CompleteSpace E]

def rawEval (k : Fin (N + 1)) (n : ℕ) : F.Smooth E →L[ℂ] (F.rawTensor E k n).X :=
  ((F.tensor E (n + k.val)).map (F.rawTensor E k n) (F.rawOut k n)).comp
    (F.eval E (n + k.val))

theorem rawEval_pure (k : Fin (N + 1)) (n : ℕ) (a : A) (e : E) :
    F.rawEval E k n (F.pureTensor E a e) = (F.rawTensor E k n).tmul ((F.raw k n).read a) e := by
  rw [rawEval, ContinuousLinearMap.comp_apply, F.eval_pure, Projective.map_tmul, F.rawOut_read]

theorem rawEval_compat (k : Fin (N + 1)) (n : ℕ) (x : F.Smooth E) :
    (F.rawTensor E k (n + 1)).map (F.rawTensor E k n) (F.rawStep k n)
      (F.rawEval E k (n + 1) x) = F.rawEval E k n x := by
  have eq : ((F.rawTensor E k (n + 1)).map (F.rawTensor E k n) (F.rawStep k n)).comp
      (F.rawEval E k (n + 1)) = F.rawEval E k n := by
    apply ContinuousLinearMap.ext_on (F.pure_dense E)
    rintro _ ⟨⟨a, e⟩, rfl⟩
    rw [ContinuousLinearMap.comp_apply, F.rawEval_pure, Projective.map_tmul,
      F.rawStep_read, F.rawEval_pure]
  exact DFunLike.congr_fun eq x

/-- Reassemble every smooth vector after projecting each of its form components. -/
theorem sum_rawEval (n : ℕ) (x : F.Smooth E) :
    ∑ k : Fin (N + 1), (F.rawTensor E k n).map (F.tensor E n) (F.rawIn k n)
      (F.rawEval E k n x) = F.eval E n x := by
  have eq : (∑ k : Fin (N + 1), ((F.rawTensor E k n).map (F.tensor E n)
      (F.rawIn k n)).comp (F.rawEval E k n)) = F.eval E n := by
    apply ContinuousLinearMap.ext_on (F.pure_dense E)
    rintro _ ⟨⟨a, e⟩, rfl⟩
    simp only [sum_apply, ContinuousLinearMap.comp_apply, F.rawEval_pure, Projective.map_tmul,
      F.rawIn_read, F.eval_pure]
    change ∑ k : Fin (N + 1), (F.tensor E n).tmul.flip e (F.read n (F.part k.val a)) =
      (F.tensor E n).tmul.flip e (F.read n a)
    rw [← map_sum, ← map_sum, F.sum_parts]
  have hx := DFunLike.congr_fun eq x
  rw [sum_apply] at hx
  exact hx

namespace Free

variable {F E} {gr : ℤ → Submodule ℂ E} (M : F.Free E gr) [IsTopologicalAddGroup A]
  (ht : F.Defining) (B : F.AlgebraBounds)

/-- The degree-k term of the differential evaluated on the unit generator. -/
def component (k : Fin (N + 1)) (n : ℕ) : E →L[ℂ] (F.rawTensor E k n).X :=
  ((F.tensor E (n + k.val)).map (F.rawTensor E k n) (F.rawOut k n)).comp
    ((M.conn ht B (n + k.val)).d.comp
      ((F.tensor E (n + k.val)).tmul (F.read (n + k.val) 1)))

theorem component_eval (k : Fin (N + 1)) (n : ℕ) (x : E) :
    M.component ht B k n x = F.rawEval E k n (M.X.d (F.pureTensor E 1 x)) := by
  rw [component, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← F.eval_pure, M.eval_chain, rawEval, ContinuousLinearMap.comp_apply]

theorem component_compat (k : Fin (N + 1)) (n : ℕ) (x : E) :
    (F.rawTensor E k (n + 1)).map (F.rawTensor E k n) (F.rawStep k n)
      (M.component ht B k (n + 1) x) = M.component ht B k n x := by
  rw [M.component_eval, M.component_eval, F.rawEval_compat]

theorem component_grade (k : Fin (N + 1)) (n : ℕ) (d : ℤ) (x : E) (hx : x ∈ gr d) :
    M.component ht B k n x ∈ (F.rawTensor E k n).piece
      (fun _ y ↦ y ∈ gr (d + 1 - k.val)) := by
  have hg : (F.tensor E (n + k.val)).tmul (F.read (n + k.val) 1) x ∈
      (M.conn ht B (n + k.val)).grade d := by
    rw [M.grade_piece]
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
    exact ⟨F.read (n + k.val) 1, x, ⟨0, d, F.grade_read _ _ _ D.one_grade, hx, zero_add d⟩, rfl⟩
  have hd := (M.conn ht B (n + k.val)).d_grade d _ hg
  rw [M.grade_piece] at hd
  exact F.rawOut_piece E k n gr (d + 1) hd

theorem sum_components (n : ℕ) (x : E) :
    ∑ k : Fin (N + 1), (F.rawTensor E k n).map (F.tensor E n) (F.rawIn k n)
      (M.component ht B k n x) =
        (M.conn ht B n).d ((F.tensor E n).tmul (F.read n 1) x) := by
  simp_rw [M.component_eval]
  rw [F.sum_rawEval, ← F.eval_pure, M.eval_chain]

end Free
end HomDescent.FormScale
