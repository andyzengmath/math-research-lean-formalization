module

public import GlobalResolutions.ProjectedImage
public import GlobalResolutions.ProjectedLinearity

@[expose] public section

/-!
# Scalar forms restricted to a closed simplex

The ambient family can have any parameter type. The submodule of restrictions
identifies two smooth representatives precisely when their form values agree
at the chosen parameter on the ordered simplex, including its boundary.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarSlice

variable {E : Type*} {p : ℕ} {x : E} {i : ℤ} {U V : Forms E ℝ p}

/-- For real coefficients the total degree is the ordinary form degree. -/
def PureAt (x : E) (i : ℤ) (U : Forms E ℝ p) : Prop :=
  ∀ d, (d.val : ℤ) ≠ i → ∀ t, t ∈ ordered p → U d (x, t) = 0

theorem smooth_zero (x : E) (p : ℕ) : SmoothSliceAt (0 : Forms E ℝ p) x :=
  fun _ t _ => ⟨Set.univ, 0, isOpen_univ, Set.mem_univ t, contDiffOn_const, fun _ _ => rfl⟩

abbrev Values (p : ℕ) :=
  (d : Fin (p + 1)) → ordered p → Times p [⋀^Fin d.val]→L[ℝ] ℝ

def restrict (x : E) (p : ℕ) : Forms E ℝ p →ₗ[ℝ] Values p where
  toFun U d t := U d (x, t.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def subspace (x : E) (p : ℕ) : Submodule ℝ (Values p) where
  carrier := {z | ∃ U, SmoothSliceAt U x ∧ restrict x p U = z}
  zero_mem' := ⟨0, smooth_zero x p, rfl⟩
  add_mem' := by
    rintro _ _ ⟨U, hu, rfl⟩ ⟨V, hv, rfl⟩
    exact ⟨U + V, hu.add hv, rfl⟩
  smul_mem' := by
    rintro c _ ⟨U, hu, rfl⟩
    exact ⟨c • U, hu.smul c, rfl⟩

/-- Inhomogeneous smooth scalar forms on the slice. -/
def Space (x : E) (p : ℕ) : Type := ↥(subspace x p)

instance instAddCommGroup : AddCommGroup (Space x p) := inferInstanceAs (AddCommGroup ↥(subspace x p))

instance instModule : Module ℝ (Space x p) := inferInstanceAs (Module ℝ ↥(subspace x p))

def eval (d : Fin (p + 1)) (t : ordered p) :
    Space x p →ₗ[ℝ] (Times p [⋀^Fin d.val]→L[ℝ] ℝ) where
  toFun z := (z : ↥(subspace x p)).val d t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[ext]
theorem ext {a b : Space x p} (h : ∀ d t, eval d t a = eval d t b) : a = b :=
  Subtype.ext (funext fun d => funext (h d))

def ofForm (hu : SmoothSliceAt U x) : Space x p :=
  (⟨restrict x p U, U, hu, rfl⟩ : ↥(subspace x p))

theorem eval_ofForm (hu : SmoothSliceAt U x) (d : Fin (p + 1)) (t : ordered p) :
    eval d t (ofForm hu) = U d (x, t.val) := rfl

theorem exists_rep (z : Space x p) : ∃ (U : Forms E ℝ p) (hu : SmoothSliceAt U x),
    ofForm hu = z := by
  obtain ⟨U, hu, he⟩ := (z : ↥(subspace x p)).property
  exact ⟨U, hu, Subtype.ext he⟩

theorem ofForm_eq_iff (hu : SmoothSliceAt U x) (hv : SmoothSliceAt V x) :
    ofForm hu = ofForm hv ↔ Projected.EqOnSlice x U V := by
  constructor
  · exact fun h d t ht => congrArg (eval d ⟨t, ht⟩) h
  · exact fun h => ext fun d t => h d t.val t.property

theorem ofForm_zero (x : E) (p : ℕ) : ofForm (smooth_zero x p) = 0 := rfl

theorem ofForm_add (hu : SmoothSliceAt U x) (hv : SmoothSliceAt V x) :
    ofForm (hu.add hv) = ofForm hu + ofForm hv := rfl

theorem ofForm_smul (hu : SmoothSliceAt U x) (c : ℝ) :
    ofForm (hu.smul c) = c • ofForm hu := rfl

end GlobalResolutions.Kernel.Bar.ScalarSlice
