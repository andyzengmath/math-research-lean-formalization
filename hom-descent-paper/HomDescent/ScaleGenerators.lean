module

public import HomDescent.ScalePair

/-!
# Form support of the finite generator matrix

Projecting a generator operator onto a single fiber and form degree
detects each excluded block. In the other direction the operator is a
finite sum of inclusions of the allowed tensor blocks.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FormScale

universe u
variable {A : Type u} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {b N : ℕ} {F : FormScale D b N} {P : Fibers.{u,u,u,u}}
  [DecidableEq P.I] [DecidableEq P.J] [IsTopologicalAddGroup A]

namespace Pair

variable (M : F.Pair P) (R : F.Parametrix)

theorem cutoff_vanish (n q : ℕ) (i : Fin (N + 1)) (hi : q ≤ i.val)
    (a : F.V n) (ha : a ∈ (M.regularizer R).F n q) : a i = 0 := by
  let V : F.V n →L[ℂ] (F.fiber i.val (F.index n i.val)).E := ContinuousLinearMap.proj i
  suffices incl : (⨆ (j : Fin (N + 1)) (_ : j.val < q), F.grade n j.val) ≤ V.ker from incl ha
  apply iSup₂_le
  intro j hj x hx
  exact hx i (by omega)

theorem supported_eq (n q : ℕ) :
    M.coordinates.supported ((M.regularizer R).F n q) = (F.shifted P).blocks.cutoff n q := by
  apply Submodule.ext
  intro x
  constructor
  · intro hx
    rintro ⟨s, i, j⟩ hi
    let L : P.B s →L[ℂ] (F.blockTensor P n i j).X := x (s, i, j)
    change L = 0
    apply ContinuousLinearMap.ext
    intro v
    change L v = 0
    dsimp only [L]
    erw [← F.blockProj_regroup_single P n x s v i j]
    exact (F.totalTensor P n).blockProj_zero_of_piece (F.blockTensor P n) i j
      (R := fun a _ ↦ a ∈ (M.regularizer R).F n q)
      (fun a _ ha ↦ Or.inl (M.cutoff_vanish R n q i hi a ha)) (hx (Pi.single s v))
  · intro hx v
    change F.regroup P n x v ∈
      (F.totalTensor P n).piece (fun a _ ↦ a ∈ (M.regularizer R).F n q)
    erw [F.regroup_apply]
    apply Submodule.sum_mem
    rintro ⟨s, i, j⟩ _
    change (F.totalTensor P n).blockIncl (F.blockTensor P n) i j (x (s, i, j) (v s)) ∈ _
    by_cases hi : i.val < q
    · apply Projective.blockIncl_mem_piece
      intro a _
      exact M.chart.readings.grade_le_cutoff n q i hi (F.grade_single n i a)
    · erw [hx (s, i, j) (Nat.le_of_not_lt hi), zero_apply, map_zero]
      exact Submodule.zero_mem _

omit [IsTopologicalAddGroup A] in
theorem form_support (F : FormScale D b N) (P : Fibers.{u,u,u,u})
    [DecidableEq P.I] [DecidableEq P.J]
    (n : ℕ) (x : (F.shifted P).blocks.X n) (q : ℕ)
    (h : ∀ v, F.regroup P n x v ∈ (F.totalTensor P n).piece (fun a _ ↦ a ∈ F.grade n q)) :
    ∀ j, (F.shifted P).blocks.form j ≠ q → x j = 0 := by
  rintro ⟨s, i, j⟩ hi
  change i.val ≠ q at hi
  let L : P.B s →L[ℂ] (F.blockTensor P n i j).X := x (s, i, j)
  change L = 0
  apply ContinuousLinearMap.ext
  intro v
  change L v = 0
  dsimp only [L]
  erw [← F.blockProj_regroup_single P n x s v i j]
  exact (F.totalTensor P n).blockProj_zero_of_piece (F.blockTensor P n) i j
    (R := fun a _ ↦ a ∈ F.grade n q)
    (fun a _ ha ↦ Or.inl (ha i (by omega))) (h (Pi.single s v))

/-- The generator data, with the multiplication, parity and form filtration
constructed on the same completed coefficients as the two modules. -/
def generators :
    GeneratorCoordinates (F.shifted P).factors M.levels M.coordinates (M.regularizer R) where
  expanded n z := F.expandedTensor P n z.2.1
  sourceProj z := ContinuousLinearMap.proj z.1
  targetIncl z := ContinuousLinearMap.single ℂ P.C z.2.2
  source_grade z _ _ hb h := hb z.1 h
  target_grade z c := P.outputGrade_single z.2.2 c
  embed n z := ContinuousLinearMap.single ℂ
    (fun i : Fin (N + 1) ↦ (F.fiber i.val (F.index n i.val)).E) z.2.1
  mul := M.bounds.mul
  parity n := (M.bounds.level n).parity
  parity_eq n z a := by
    have h := (M.bounds.level n).sign z.2.1.val _ (F.grade_single n z.2.1 a)
    rw [zpow_natCast] at h
    exact h
  out n := ContinuousLinearEquiv.refl ℂ (F.totalTensor P n).X
  gen := M.blocks.gen
  evaluate := M.blocks.evaluate
  regroup := F.regroup_sum P
  filtration := M.supported_eq R
  form_support := form_support F P

end Pair
end HomDescent.FormScale
