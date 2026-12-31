module

public import GlobalResolutions.ScalarFamily

@[expose] public section

/-!
# Internal grading of the family algebra

Slice evaluations detect disjointness of the degrees. Isolating the finitely
many ordinary degrees of a common representative gives spanning in the
jointly smooth subspace.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    {p : ℕ} {U V : Forms E ℝ p} {i j : ℤ}

def part (P : Set E) (p : ℕ) (i : ℤ) : Submodule ℝ (Space P p) where
  carrier := {a | ∀ x : P, atParam x p a ∈ ScalarSlice.part x.val p i}
  zero_mem' x := (ScalarSlice.part x.val p i).zero_mem
  add_mem' ha hb x := (ScalarSlice.part x.val p i).add_mem (ha x) (hb x)
  smul_mem' c _ ha x := (ScalarSlice.part x.val p i).smul_mem c (ha x)

theorem ofForm_mem (hu : SmoothForms P U) :
    ofForm hu ∈ part P p i ↔ ∀ x ∈ P, ScalarSlice.PureAt x i U :=
  ⟨fun h x hx => (ScalarSlice.ofForm_mem (hu.slice hx)).mp (h ⟨x, hx⟩),
    fun h x => (ScalarSlice.ofForm_mem (hu.slice x.property)).mpr (h x x.property)⟩

theorem part_outside (P : Set E) (p : ℕ) (hi : i < 0 ∨ (p : ℤ) < i) : part P p i = ⊥ := by
  refine (part P p i).eq_bot_iff.mpr fun a ha => ext fun x => ?_
  rw [map_zero]
  have hx := ha x
  rwa [ScalarSlice.part_outside x.val p hi, Submodule.mem_bot] at hx

theorem isolate_mem (hu : SmoothForms P U) (a : ℕ) :
    ofForm (hu.isolate a) ∈ part P p a :=
  fun x => ScalarSlice.isolate_mem (hu.slice x.property) a

theorem sum_isolate (hu : SmoothForms P U) :
    ∑ a : Fin (p + 1), ofForm (hu.isolate a.val) = ofForm hu := by
  apply ext
  intro x
  rw [map_sum]
  exact ScalarSlice.sum_isolate (hu.slice x.property)

theorem internal (P : Set E) (p : ℕ) : DirectSum.IsInternal (part P p) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · intro i
    refine Submodule.disjoint_def.mpr fun a ha ho => ext fun x => ?_
    rw [map_zero]
    have hle : (⨆ j, ⨆ (_ : j ≠ i), part P p j) ≤
        (⨆ j, ⨆ (_ : j ≠ i), ScalarSlice.part x.val p j).comap (atParam x p).toLinearMap := by
      refine iSup₂_le fun j hj b hb => ?_
      exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj (hb x))
    exact Submodule.disjoint_def.mp
      ((ScalarSlice.internal x.val p).submodule_iSupIndep i) _ (ha x) (hle ho)
  · apply Submodule.eq_top_iff'.mpr
    intro a
    obtain ⟨U, hu, rfl⟩ := exists_rep a
    rw [← sum_isolate hu]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.mem_iSup_of_mem (b.val : ℤ) (isolate_mem hu b.val)

def grade (P : Set E) (p : ℕ) : Balanced.Grading (Space P p) :=
  ⟨part P p, (internal P p).chooseDecomposition⟩

theorem mul_mem {a b : Space P p} (ha : a ∈ part P p i) (hb : b ∈ part P p j) :
    a * b ∈ part P p (i + j) :=
  fun x => ScalarSlice.mul_mem (ha x) (hb x)

def ringGrade (P : Set E) (p : ℕ) : Balanced.RingGrade (Space P p) where
  grade := grade P p
  one_mem x := ScalarSlice.one_mem x.val p
  mul_mem := mul_mem

theorem gradedComm (P : Set E) (p : ℕ) : (ringGrade P p).GradedComm := by
  intro i j a b ha hb
  apply ext
  intro x
  rw [map_zsmul, map_mul, map_mul]
  exact ScalarSlice.gradedComm x.val p (ha x) (hb x)

def slice (x : P) (p : ℕ) :
    Balanced.ScalarMap (ringGrade P p) (ScalarSlice.ringGrade x.val p) where
  hom := atParam x p
  preserves ha := ha x

theorem slice_ofForm (hu : SmoothForms P U) (x : P) :
    (slice x p).hom (ofForm hu) = ScalarSlice.ofForm (hu.slice x.property) := rfl

end GlobalResolutions.Kernel.Bar.ScalarFamily
