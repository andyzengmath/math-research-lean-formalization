module

public import HomDescent.Components
public import HomDescent.FormGrade
public import HomDescent.ProjectedRegularizer

/-!
# Coefficient coordinates in a generator tower

A graded linear homeomorphism at each level transports the finite product
of form completions to the coefficient space of the generator tower.
Compatibility on smooth coefficients suffices for every iterated transition.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FormScale

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {b N : ℕ} {T : Tower}

/-- A choice of coefficient coordinates respecting the graded smooth readings. -/
structure Chart (F : FormScale D b N) (G : T.Coordinates) where
  equiv : ∀ n, F.V n ≃L[ℂ] G.A n
  form : ∀ n i x, equiv n x ∈ G.formDegree n i ↔ x ∈ F.grade n i
  transition : ∀ n a, G.p n (equiv (n + 1) (F.read (n + 1) a)) = equiv n (F.read n a)

namespace Chart

variable {F : FormScale D b N} {G : T.Coordinates} (H : F.Chart G)

/-- Transport the dense projections, closed grades and finite form bound. -/
def readings : Tower.Coordinates.FormReadings D G N where
  read n := (H.equiv n).toLinearEquiv.toLinearMap.comp (F.read n)
  dense n := (H.equiv n).surjective.denseRange.comp (F.dense n) (H.equiv n).continuous
  compat := H.transition
  grade n i a ha := (H.form n i _).mpr (F.grade_read n i a ha)
  closed n i := by
    have he : (G.formDegree n i : Set (G.A n)) =
        (H.equiv n).symm ⁻¹' (F.grade n i : Set (F.V n)) := by
      ext y
      change y ∈ G.formDegree n i ↔ (H.equiv n).symm y ∈ F.grade n i
      rw [← H.form, (H.equiv n).apply_symm_apply]
    rw [he]
    exact (F.grade_closed n i).preimage (H.equiv n).symm.continuous
  grade_dense n i := by
    intro y hy
    obtain ⟨x, rfl⟩ := (H.equiv n).surjective y
    have h := mem_closure_image (H.equiv n).continuous.continuousAt
      (F.grade_dense n i ((H.form n i x).mp hy))
    rw [Set.image_image] at h
    exact h
  spans n := by
    apply top_unique
    intro y _
    obtain ⟨x, rfl⟩ := (H.equiv n).surjective y
    rw [← F.sum_masks n x, map_sum]
    exact Submodule.sum_mem _ fun i _ ↦
      (le_iSup (fun j : Fin (N + 1) ↦ G.formDegree n j.val) i)
        ((H.form n i.val _).mpr (F.mask_mem n i.val x))
  negative n := by
    apply bot_unique
    intro y hy
    obtain ⟨x, rfl⟩ := (H.equiv n).surjective y
    have hx := (H.form n (-1) x).mp hy
    rw [F.grade_outside n (-1) (Or.inl (by omega)), Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact Submodule.zero_mem _

theorem readings_read (n : ℕ) (x : A) :
    H.readings.read n x = H.equiv n (F.read n x) := rfl

theorem drop_read (n k : ℕ) (x : A) :
    G.drop n k (H.equiv (n + k) (F.read (n + k) x)) = H.equiv n (F.read n x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [G.drop_succ, ContinuousLinearMap.comp_apply]
    exact (congrArg (G.drop n k) (H.transition (n + k) x)).trans ih

theorem link_read {m n : ℕ} (h : m = n + 1) (x : A) :
    G.link h (H.equiv m (F.read m x)) = H.equiv n (F.read n x) := by
  subst m
  exact H.transition n x

/-- Conjugate a bounded coefficient operator between two levels. -/
def map {m n : ℕ} (f : F.V m →L[ℂ] F.V n) : G.A m →L[ℂ] G.A n :=
  (H.equiv n).toContinuousLinearMap.comp (f.comp (H.equiv m).symm.toContinuousLinearMap)

theorem map_apply {m n : ℕ} (f : F.V m →L[ℂ] F.V n) (x : F.V m) :
    H.map f (H.equiv m x) = H.equiv n (f x) := by
  change H.equiv n (f ((H.equiv m).symm (H.equiv m x))) = _
  rw [(H.equiv m).symm_apply_apply]

end Chart
end HomDescent.FormScale
