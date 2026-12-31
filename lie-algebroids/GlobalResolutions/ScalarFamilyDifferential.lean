module

public import GlobalResolutions.ScalarFamilyGrade

@[expose] public section

/-!
# The relative differential and restriction to a parameter

The pointwise differential stays in the image because differentiating a
joint representative along the simplex preserves joint smoothness.
All differential identities can then be tested on the slices.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    {p : ℕ} {U V : Forms E ℝ p}

theorem d_mem_subalgebra (a : Space P p) :
    (fun x : P => ScalarSlice.d x.val p (atParam x p a)) ∈ subalgebra P p := by
  obtain ⟨U, hu, rfl⟩ := exists_rep a
  exact ⟨differential U, hu.differential, funext fun x =>
    (ScalarSlice.d_ofForm (hu.slice x.property)).symm⟩

def d (P : Set E) (p : ℕ) : Space P p →ₗ[ℝ] Space P p where
  toFun a := (⟨_, d_mem_subalgebra a⟩ : ↥(subalgebra P p))
  map_add' a b := ext fun x =>
    map_add (ScalarSlice.d x.val p) (atParam x p a) (atParam x p b)
  map_smul' c a := ext fun x => map_smul (ScalarSlice.d x.val p) c (atParam x p a)

theorem atParam_d (x : P) (a : Space P p) :
    atParam x p (d P p a) = ScalarSlice.d x.val p (atParam x p a) := rfl

theorem d_ofForm (hu : SmoothForms P U) :
    d P p (ofForm hu) = ofForm hu.differential :=
  ext fun x => ScalarSlice.d_ofForm (hu.slice x.property)

theorem d_mem {i : ℤ} {a : Space P p} (ha : a ∈ part P p i) :
    d P p a ∈ part P p (i + 1) :=
  fun x => ScalarSlice.d_mem (ha x)

theorem d_square (a : Space P p) : d P p (d P p a) = 0 :=
  ext fun x => ScalarSlice.d_square (atParam x p a)

theorem d_leibniz {i : ℤ} {a : Space P p} (ha : a ∈ part P p i) (b : Space P p) :
    d P p (a * b) = d P p a * b + koszul i • (a * d P p b) := by
  apply ext
  intro x
  rw [map_add, map_zsmul]
  exact ScalarSlice.d_leibniz (ha x) (atParam x p b)

def dg (P : Set E) (p : ℕ) : Balanced.Differential (ringGrade P p) where
  toLinearMap := d P p
  degree := d_mem
  square := d_square
  leibniz := d_leibniz

theorem slice_commutes (x : P) (p : ℕ) :
    (slice x p).Commutes (dg P p) (ScalarSlice.dg x.val p) := fun _ => rfl

theorem d_constant (P : Set E) (p : ℕ) (c : ℝ) : d P p (algebraMap ℝ (Space P p) c) = 0 :=
  ext fun x => ScalarSlice.d_constant x.val p c

theorem d_dimension_zero (a : Space P 0) : d P 0 a = 0 :=
  ext fun x => ScalarSlice.d_dimension_zero (atParam x 0 a)

end GlobalResolutions.Kernel.Bar.ScalarFamily
