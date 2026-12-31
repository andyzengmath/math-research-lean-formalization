module

public import GlobalResolutions.ScalarSlicePoint

@[expose] public section

/-!
# Changing the parameter label of a single slice

The restricted field of alternating maps is independent of its label.
Changing the label preserves multiplication, grading and the differential.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarSlice

variable {E F : Type*} {x : E} {y : F} {p : ℕ} {U : Forms E ℝ p}

theorem smooth_const_family (y : F) (hu : SmoothSliceAt U x) :
    SmoothSliceAt (changeParameter (fun _ : F => x) U) y := hu

def relabelLinear (x : E) (y : F) (p : ℕ) : Space x p →ₗ[ℝ] Space y p where
  toFun a := (⟨(a : ↥(subspace x p)).val, by
    obtain ⟨U, hu, rfl⟩ := exists_rep a
    exact ⟨_, smooth_const_family y hu, rfl⟩⟩ : ↥(subspace y p))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem relabelLinear_mul (y : F) (a b : Space x p) :
    relabelLinear x y p (a * b) = relabelLinear x y p a * relabelLinear x y p b := by
  obtain ⟨U, hu, rfl⟩ := exists_rep a
  obtain ⟨V, hv, rfl⟩ := exists_rep b
  apply ext
  intro k t
  apply ContinuousAlternatingMap.ext
  intro v
  change eval k t (ofForm hu * ofForm hv) v =
    eval k t (ofForm (smooth_const_family y hu) * ofForm (smooth_const_family y hv)) v
  rw [eval_mul, eval_mul]
  rfl

def relabel (x : E) (y : F) (p : ℕ) :
    Balanced.ScalarMap (ringGrade x p) (ringGrade y p) where
  hom := AlgHom.ofLinearMap (relabelLinear x y p) (by
    apply ext
    intro k t
    cases k using Fin.cases <;> rfl) (relabelLinear_mul y)
  preserves ha d hd t := ha d hd t

theorem eval_relabel (y : F) (a : Space x p) (k : Fin (p + 1)) (t : ordered p) :
    eval k t ((relabel x y p).hom a) = eval k t a := rfl

theorem relabel_ofForm (y : F) (hu : SmoothSliceAt U x) :
    (relabel x y p).hom (ofForm hu) = ofForm (smooth_const_family y hu) := rfl

theorem relabel_inverse (y : F) (a : Space x p) :
    (relabel y x p).hom ((relabel x y p).hom a) = a := rfl

theorem relabel_commutes (x : E) (y : F) (p : ℕ) :
    (relabel x y p).Commutes (dg x p) (dg y p) := by
  intro a
  obtain ⟨U, hu, rfl⟩ := exists_rep a
  change (relabel x y p).hom (d x p (ofForm hu)) = d y p ((relabel x y p).hom (ofForm hu))
  rw [d_ofForm, relabel_ofForm, relabel_ofForm, d_ofForm]
  exact ofForm_congr (changeParameter_differential (fun _ : F => x) U).symm

end GlobalResolutions.Kernel.Bar.ScalarSlice
