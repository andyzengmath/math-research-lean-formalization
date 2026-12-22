module

public import GlobalResolutions.BarSeriesGrading
public import GlobalResolutions.BarOriginalFaces
public import GlobalResolutions.BarOriginalCuts

@[expose] public section

/-!
# Object blocks and internal degrees in the full coboundary and cuts

For output simplex dimension r both operations have internal degree
`outputDegree m + 1 - r`. The coboundary uses a face of dimension r - 1.
At a cut the two unsuspended output degrees add to `outputDegree m + 1`.
Their simplex dimensions add to r and their object displacements add to k.
-/

open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Kernel.Twist.Grading
open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar

variable {k : ℕ}

/-- The two lists of morphisms partition the original list. Unsuspension
contributes one to each of the two outputs. -/
theorem outputDegree_cut (m : Fin k → ℤ) (a : Fin (k + 1)) :
    outputDegree (frontDegrees m a) + outputDegree (backDegrees m a) =
      outputDegree m + 1 := by
  let e := finCongr (show a.val + (k - a.val) = k by omega)
  have h := e.sum_comp (fun i => m i - 1)
  have hf (i : Fin (k - a.val)) :
      m (e (Fin.natAdd a.val i)) = frontDegrees m a i :=
    congrArg m (Fin.ext (Nat.add_comm a.val i.val))
  have hb (i : Fin a.val) :
      m (e (Fin.castAdd (k - a.val) i)) = backDegrees m a i := rfl
  rw [Fin.sum_univ_add] at h
  simp_rw [hf, hb] at h
  unfold outputDegree
  omega

variable {E n : Type*} [Fintype n] [DecidableEq n]
    {grade : n → ℤ} {m : Fin k → ℤ} {x : E}

section Faces

variable {p l : ℕ} {obj : n → Fin (l + 1)} {f : Input k → Forms E (Matrix n n ℝ) (p + 1)}
    (hf : ∀ i, HasShift obj grade (Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1) i)
      (inputDegree m i) (f i) x)

include hf

private theorem shift_faceInput (i : Fin (p + 2)) (a : Input k) :
    HasShift obj grade (Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1) a)
      (inputDegree m a) (faceInput f i a) x :=
  (hf a).pull (Face.omitVertex i)

theorem faceExpanded_mem_shift (z : Fin (p + 2) × ExpansionIndex p k) :
    faceExpanded m f z x ∈ shift obj grade k (outputDegree m + 1 - (p + 1 : ℕ)) := by
  unfold faceExpanded
  refine Submodule.smul_mem _ _ ?_
  simpa using expanded_mem_shift (shift_faceInput hf z.1) z.2

theorem originalFaceTerm_mem_shift (z : Fin (p + 2) × ExpansionIndex (p + 1) k) :
    originalFaceTerm m f z x ∈ shift obj grade k (outputDegree m + 1 - (p + 1 : ℕ)) := by
  by_cases h : z ∈ Set.range (faceEmbedding p k)
  · obtain ⟨u, rfl⟩ := h
    rw [originalFaceTerm_embed]
    exact faceExpanded_mem_shift hf u
  · rw [originalFaceTerm_zero m f z h]
    exact Submodule.zero_mem _

theorem faceTerm_mem_shift (z : Fin (p + 2) × Counts k) :
    faceTerm m f z x ∈ shift obj grade k (outputDegree m + 1 - (p + 1 : ℕ)) := by
  rw [faceTerm_eq_sum]
  exact Submodule.sum_mem _ fun a _ => faceExpanded_mem_shift hf (z.1, ⟨z.2, a⟩)

theorem faceGroup_mem_shift (j : Counts k) :
    faceGroup m f j x ∈ shift obj grade k (outputDegree m + 1 - (p + 1 : ℕ)) :=
  Submodule.sum_mem _ fun i _ => faceTerm_mem_shift hf (i, j)

theorem faces_mem_shift :
    faces m f x ∈ shift obj grade k (outputDegree m + 1 - (p + 1 : ℕ)) := by
  unfold faces
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  simpa using series_mem_shift (shift_faceInput hf i)

end Faces

section Cuts

variable (p q : ℕ) {l : ℕ} {obj : n → Fin (l + 1)}

omit [DecidableEq n] in
private theorem cut_product_mem_shift (m : Fin k → ℤ) (a : Fin (k + 1)) {U V : Matrix n n ℝ}
    (hU : U ∈ shift obj grade (∑ _ : Fin (k - a.val), (1 : ℤ))
      (outputDegree (frontDegrees m a) - p))
    (hV : V ∈ shift obj grade (∑ _ : Fin a.val, (1 : ℤ))
      (outputDegree (backDegrees m a) - q)) :
    U * V ∈ shift obj grade k (outputDegree m + 1 - (p + q : ℕ)) := by
  have h := mul_mem_shift hU hV
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  have he : ((k - a.val : ℕ) : ℤ) + a.val = k := by omega
  rw [he, sub_add_sub_comm, outputDegree_cut, ← Nat.cast_add] at h
  exact h

variable {f : Input k → Forms E (Matrix n n ℝ) (p + q)}
    (hf : ∀ i, HasShift obj grade (Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1) i)
      (inputDegree m i) (f i) x)

include hf

private theorem shift_front (a : Fin (k + 1)) (i : Input (k - a.val)) :
    HasShift obj grade (Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1) i)
      (inputDegree (frontDegrees m a) i) (cutFront p q f a i) x := by
  cases i <;> exact (hf (frontInput a _)).pull (Face.front p q)

private theorem shift_back (a : Fin (k + 1)) (i : Input a.val) :
    HasShift obj grade (Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1) i)
      (inputDegree (backDegrees m a) i) (cutBack p q f a i) x := by
  cases i <;> exact (hf (backInput a _)).pull (Face.back p q)

theorem cutExpanded_mem_shift (z : CutExpansion p q k) :
    cutExpanded p q m f z x ∈ shift obj grade k (outputDegree m + 1 - (p + q : ℕ)) := by
  unfold cutExpanded
  refine Submodule.smul_mem _ _ ?_
  exact cut_product_mem_shift p q m z.1.index
    (expanded_mem_shift (shift_front p q hf z.1.index) _)
    (expanded_mem_shift (shift_back p q hf z.1.index) _)

theorem originalCutTerm_mem_shift (z : OriginalCutIndex (p + q) k) :
    originalCutTerm p q m f z x ∈ shift obj grade k (outputDegree m + 1 - (p + q : ℕ)) := by
  by_cases h : z ∈ Set.range (cutEmbedding p q k)
  · obtain ⟨u, rfl⟩ := h
    rw [originalCutTerm_embed]
    exact cutExpanded_mem_shift p q hf u
  · rw [originalCutTerm_zero p q m f z h]
    exact Submodule.zero_mem _

theorem cutTerm_mem_shift (u : Cut k) :
    cutTerm p q m f u x ∈ shift obj grade k (outputDegree m + 1 - (p + q : ℕ)) := by
  rw [cutTerm_eq_sum]
  exact Submodule.sum_mem _ fun a _ => cutExpanded_mem_shift p q hf ⟨u, a⟩

theorem cuts_mem_shift :
    cuts p q m f x ∈ shift obj grade k (outputDegree m + 1 - (p + q : ℕ)) := by
  unfold cuts
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
  exact cut_product_mem_shift p q m a
    (series_mem_shift (shift_front p q hf a)) (series_mem_shift (shift_back p q hf a))

end Cuts

section Endpoints

variable {obj : n → Fin (k + 1)}

theorem faces_endpoints {p : ℕ} {f : Input k → Forms E (Matrix n n ℝ) (p + 1)}
    (hf : ∀ i, HasShift obj grade (Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1) i)
      (inputDegree m i) (f i) x)
    (r c : n) (h : faces m f x r c ≠ 0) :
    obj r = Fin.last k ∧ obj c = 0 ∧ grade r - grade c = outputDegree m + 1 - (p + 1 : ℕ) :=
  endpoints (faces_mem_shift hf) r c h

variable (p q : ℕ) {f : Input k → Forms E (Matrix n n ℝ) (p + q)}
    (hf : ∀ i, HasShift obj grade (Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1) i)
      (inputDegree m i) (f i) x)

include hf

/-- In every nonzero summand of the matrix product the intermediate
index belongs to object a, including both ends of the object list. -/
theorem cutFactors_endpoints (a : Fin (k + 1)) (r i c : n)
    (h : series (frontDegrees m a) (cutFront p q f a) x r i *
      series (backDegrees m a) (cutBack p q f a) x i c ≠ 0) :
    obj r = Fin.last k ∧ obj i = a ∧ obj c = 0 ∧
    grade r - grade i = outputDegree (frontDegrees m a) - p ∧
    grade i - grade c = outputDegree (backDegrees m a) - q := by
  obtain ⟨hr, hu⟩ := series_mem_shift (shift_front p q hf a) r i (left_ne_zero_of_mul h)
  obtain ⟨hc, hv⟩ := series_mem_shift (shift_back p q hf a) i c (right_ne_zero_of_mul h)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hr hc
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, hu, hv⟩
  · rw [Fin.val_last]
    omega
  · omega
  · rw [Fin.val_zero]
    omega

theorem cuts_endpoints (r c : n) (h : cuts p q m f x r c ≠ 0) :
    obj r = Fin.last k ∧ obj c = 0 ∧ grade r - grade c = outputDegree m + 1 - (p + q : ℕ) :=
  endpoints (cuts_mem_shift p q hf) r c h

end Endpoints

end GlobalResolutions.Kernel.Bar
