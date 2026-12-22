module

public import HomDescent.FormScale

/-!
# Homogeneous subspaces of the shifted completion

A closed coordinate axis is the closure of the corresponding smooth
grade. The finitely many coordinate projections sum to the identity.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FormScale

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {b N : ℕ} (F : FormScale D b N)

/-- Coefficient vectors supported in a single form degree. -/
def grade (n : ℕ) (d : ℤ) : Submodule ℂ (F.V n) where
  carrier := {x | ∀ i : Fin (N + 1), (i.val : ℤ) ≠ d → x i = 0}
  zero_mem' _ _ := rfl
  add_mem' {x y} hx hy i h := by rw [Pi.add_apply, hx i h, hy i h, add_zero]
  smul_mem' c x hx i h := by rw [Pi.smul_apply, hx i h, smul_zero]

theorem grade_closed (n d) : IsClosed (F.grade n d : Set (F.V n)) := by
  change IsClosed {x : F.V n | ∀ i : Fin (N + 1), (i.val : ℤ) ≠ d → x i = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_apply i) continuous_const

theorem grade_read (n d) (x : A) (hx : x ∈ D.grade d) :
    F.read n x ∈ F.grade n d :=
  fun i hi ↦ F.fiber_read_grade hx i.val _ hi

theorem grade_outside (n : ℕ) (d : ℤ) (h : d < 0 ∨ (N : ℤ) < d) : F.grade n d = ⊥ := by
  apply bot_unique
  intro x hx
  rw [Submodule.mem_bot]
  exact funext fun i ↦ hx i (by omega)

/-- The coordinate projection, considered as an endomorphism of the level. -/
def mask (n q : ℕ) : F.V n →L[ℂ] F.V n :=
  ContinuousLinearMap.pi fun i : Fin (N + 1) ↦
    if i.val = q then ContinuousLinearMap.proj i else 0

theorem mask_apply (n q : ℕ) (x : F.V n) (i : Fin (N + 1)) :
    F.mask n q x i = if i.val = q then x i else 0 := by
  change (if i.val = q then (ContinuousLinearMap.proj i :
    F.V n →L[ℂ] (F.fiber i.val (F.index n i.val)).E) else 0) x = _
  split <;> rfl

theorem mask_mem (n q : ℕ) (x : F.V n) : F.mask n q x ∈ F.grade n q := by
  intro i h
  rw [F.mask_apply, ite_eq_right (by omega)]

theorem mask_read (n q : ℕ) (x : A) : F.mask n q (F.read n x) = F.read n (F.part q x) := by
  funext i
  rw [F.mask_apply, F.read_part]

theorem mask_self (n q : ℕ) {x : F.V n} (h : x ∈ F.grade n q) : F.mask n q x = x := by
  funext i
  rw [F.mask_apply]
  split
  · rfl
  · exact (h i (by omega)).symm

theorem sum_masks (n) (x : F.V n) : ∑ i : Fin (N + 1), F.mask n i.val x = x := by
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [F.mask_apply, ite_eq_left rfl]
  · intro j _ hj
    rw [F.mask_apply, ite_eq_right (fun h ↦ hj (Fin.ext h.symm))]

theorem spans (n) : (⨆ i : Fin (N + 1), F.grade n i.val) = ⊤ := by
  apply top_unique
  intro x _
  rw [← F.sum_masks n x]
  exact Submodule.sum_mem _ fun i _ ↦
    (le_iSup (fun j : Fin (N + 1) ↦ F.grade n j.val) i) (F.mask_mem n i.val x)

theorem grade_spans (n) : (⨆ i : ℤ, F.grade n i) = ⊤ := by
  apply top_unique
  rw [← F.spans n]
  exact iSup_le fun i ↦ le_iSup (F.grade n) i.val

theorem grade_dense (n d) :
    (F.grade n d : Set (F.V n)) ⊆ closure (F.read n '' (D.grade d : Set A)) := by
  intro x hx
  by_cases hd : d < 0
  · change x ∈ F.grade n d at hx
    rw [F.grade_outside n d (Or.inl hd), Submodule.mem_bot] at hx
    exact subset_closure ⟨0, (D.grade d).zero_mem, (map_zero _).trans hx.symm⟩
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, d = (q : ℤ) := ⟨d.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  rw [← F.mask_self n q hx]
  refine (F.dense n).induction_on x (isClosed_closure.preimage (F.mask n q).continuous) ?_
  intro a
  exact subset_closure ⟨F.part q a, F.mem q a, (F.mask_read n q a).symm⟩

/-- Extend an operator of a fixed form degree across a dense graded reading. -/
theorem extend_grade {m n : ℕ} {i j : ℤ} (T : F.V m →L[ℂ] F.V n)
    (h : ∀ a, a ∈ D.grade i → T (F.read m a) ∈ F.grade n j)
    {x} (hx : x ∈ F.grade m i) : T x ∈ F.grade n j := by
  apply closure_minimal _ ((F.grade_closed n j).preimage T.continuous) (F.grade_dense m i hx)
  rintro _ ⟨a, ha, rfl⟩
  exact h a ha

end HomDescent.FormScale
