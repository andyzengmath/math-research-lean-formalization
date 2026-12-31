module

public import GlobalResolutions.ScalarSlice
public import GlobalResolutions.BarIsolate
public import GlobalResolutions.BalancedGrading

@[expose] public section

/-!
# The internal integer grading of a scalar slice

Every restricted family is the sum of its ordinary-degree fields. Evaluation
in a single degree kills the sum of the other pieces.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarSlice

variable {E : Type*} {p : ℕ} {x : E} {i : ℤ} {U : Forms E ℝ p}

/-- Only a component with ordinary degree i can survive. -/
def part (x : E) (p : ℕ) (i : ℤ) : Submodule ℝ (Space x p) where
  carrier := {z | ∀ d, (d.val : ℤ) ≠ i → ∀ t, eval d t z = 0}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := by
    intro a b ha hb d hd t
    rw [map_add, ha d hd t, hb d hd t, add_zero]
  smul_mem' := by
    intro c a ha d hd t
    rw [map_smul, ha d hd t, smul_zero]

theorem ofForm_mem (hu : SmoothSliceAt U x) :
    ofForm hu ∈ part x p i ↔ PureAt x i U :=
  ⟨fun h d hd t ht => h d hd ⟨t, ht⟩, fun h d hd t => h d hd t.val t.property⟩

theorem part_outside (x : E) (p : ℕ) (hi : i < 0 ∨ (p : ℤ) < i) : part x p i = ⊥ := by
  refine (part x p i).eq_bot_iff.mpr fun z hz => ext fun d t => ?_
  rw [map_zero]
  exact hz d (by omega) t

theorem smooth_isolate (hu : SmoothSliceAt U x) (a : ℕ) :
    SmoothSliceAt (isolate U a) x := by
  intro d
  rw [isolate]
  split
  · exact hu d
  · exact smooth_zero x p d

theorem isolate_mem (hu : SmoothSliceAt U x) (a : ℕ) :
    ofForm (smooth_isolate hu a) ∈ part x p a := by
  rw [ofForm_mem]
  intro d hd t ht
  rw [isolate, ite_eq_right (by omega)]
  rfl

theorem sum_isolate (hu : SmoothSliceAt U x) :
    ∑ a : Fin (p + 1), ofForm (smooth_isolate hu a.val) = ofForm hu := by
  apply ext
  intro d t
  rw [map_sum, Fintype.sum_eq_single d]
  · rw [eval_ofForm, isolate, ite_eq_left rfl, eval_ofForm]
  · intro a h
    rw [eval_ofForm, isolate, ite_eq_right (fun he => h (Fin.ext he.symm))]
    rfl

theorem internal (x : E) (p : ℕ) : DirectSum.IsInternal (part x p) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · intro i
    refine Submodule.disjoint_def.mpr fun z hz ho => ext fun d t => ?_
    rw [map_zero]
    by_cases h : (d.val : ℤ) = i
    · have hker : (⨆ j, ⨆ (_ : j ≠ i), part x p j) ≤ LinearMap.ker (eval d t) := by
        refine iSup₂_le fun j hj w hw => ?_
        exact hw d (fun he => hj (he.symm.trans h)) t
      exact hker ho
    · exact hz d h t
  · apply Submodule.eq_top_iff'.mpr
    intro z
    obtain ⟨U, hu, rfl⟩ := exists_rep z
    rw [← sum_isolate hu]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.mem_iSup_of_mem (a.val : ℤ) (isolate_mem hu a.val)

def grade (x : E) (p : ℕ) : Balanced.Grading (Space x p) :=
  ⟨part x p, (internal x p).chooseDecomposition⟩

end GlobalResolutions.Kernel.Bar.ScalarSlice
