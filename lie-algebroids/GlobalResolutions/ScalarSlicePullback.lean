module

public import GlobalResolutions.ScalarSlicePull
public import GlobalResolutions.ScalarSliceDifferential
public import GlobalResolutions.BarSimplexFramed

@[expose] public section

/-!
# Functorial scalar pullback

Every simplex operator gives a graded algebra map that commutes with the
relative differential, including when the operator repeats vertices.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarSlice

variable {E : Type*} {x : E} {p q r : ℕ} {U : Forms E ℝ p} (σ : SimplexMap p q)

def pullValue (a : Space x p) : Space x q :=
  ofForm (pull_smooth σ (smooth_rep a))

theorem pullValue_ofForm (hu : SmoothSliceAt U x) :
    pullValue σ (ofForm hu) = ofForm (pull_smooth σ hu) :=
  (ofForm_eq_iff _ _).mpr (pull_congr σ (rep_ofForm hu))

def pullLinear (x : E) : Space x p →ₗ[ℝ] Space x q where
  toFun := pullValue σ
  map_add' := by
    intro a b
    obtain ⟨U, hu, rfl⟩ := exists_rep a
    obtain ⟨V, hv, rfl⟩ := exists_rep b
    rw [← ofForm_add, pullValue_ofForm, pullValue_ofForm, pullValue_ofForm, ← ofForm_add]
    exact ofForm_congr (σ.pull_add U V)
  map_smul' := by
    intro c a
    obtain ⟨U, hu, rfl⟩ := exists_rep a
    rw [← ofForm_smul, pullValue_ofForm, pullValue_ofForm, RingHom.id_apply, ← ofForm_smul]
    exact ofForm_congr (σ.pull_smul c U)

theorem pullLinear_ofForm (hu : SmoothSliceAt U x) :
    pullLinear σ x (ofForm hu) = ofForm (pull_smooth σ hu) := pullValue_ofForm σ hu

theorem pullLinear_mul (a b : Space x p) :
    pullLinear σ x (a * b) = pullLinear σ x a * pullLinear σ x b := by
  induction a using (grade x p).induction with
  | add a c ha hc => rw [add_mul, map_add, ha, hc, map_add, add_mul]
  | hom i a ha =>
    obtain ⟨U, hu, rfl⟩ := exists_rep a
    obtain ⟨V, hv, rfl⟩ := exists_rep b
    have hi := (ofForm_mem hu).mp ha
    rw [mul_ofForm hu hv hi, pullLinear_ofForm, pullLinear_ofForm, pullLinear_ofForm,
      mul_ofForm _ _ (pull_pure σ hi)]
    exact ofForm_congr (σ.pull_product i U V)

def pullback (x : E) : Balanced.ScalarMap (ringGrade x p) (ringGrade x q) where
  hom := AlgHom.ofLinearMap (pullLinear σ x) (by
    change pullLinear σ x (ofForm (smooth_constant x p 1)) = ofForm (smooth_constant x q 1)
    rw [pullLinear_ofForm]
    exact ofForm_congr (σ.pull_constantForm 1)) (pullLinear_mul σ)
  preserves := by
    intro i a ha
    obtain ⟨U, hu, rfl⟩ := exists_rep a
    change pullLinear σ x (ofForm hu) ∈ part x q i
    rw [pullLinear_ofForm, ofForm_mem]
    exact pull_pure σ ((ofForm_mem hu).mp ha)

theorem pullback_ofForm (hu : SmoothSliceAt U x) :
    (pullback σ x).hom (ofForm hu) = ofForm (pull_smooth σ hu) := pullLinear_ofForm σ hu

theorem pullback_commutes (x : E) :
    (pullback σ x).Commutes (dg x p) (dg x q) := by
  intro a
  obtain ⟨U, hu, rfl⟩ := exists_rep a
  change (pullback σ x).hom (d x p _) = d x q ((pullback σ x).hom _)
  rw [pullback_ofForm, d_ofForm, d_ofForm, pullback_ofForm]
  exact (ofForm_eq_iff _ _).mpr (pull_differential σ hu)

theorem pullback_top (a : Space x p) : (pullback (Face.top p) x).hom a = a := by
  obtain ⟨U, hu, rfl⟩ := exists_rep a
  rw [pullback_ofForm]
  exact ofForm_congr (SimplexMap.pull_top U)

theorem pullback_comp (τ : SimplexMap q r) (a : Space x p) :
    (pullback (σ.comp τ) x).hom a = (pullback τ x).hom ((pullback σ x).hom a) := by
  obtain ⟨U, hu, rfl⟩ := exists_rep a
  rw [pullback_ofForm, pullback_ofForm, pullback_ofForm]
  exact ofForm_congr (σ.pull_comp τ U)

end GlobalResolutions.Kernel.Bar.ScalarSlice
