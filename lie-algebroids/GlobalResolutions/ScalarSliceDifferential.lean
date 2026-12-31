module

public import GlobalResolutions.ScalarSliceRing
public import GlobalResolutions.GaugeCurvature
public import GlobalResolutions.BalancedDifferential

@[expose] public section

/-!
# Relative exterior differentiation on the restriction algebra

Differentiation uses the ordered simplex as its domain. The differential
therefore depends only on the restricted values, also at a corner.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarSlice

variable {E : Type*} {p : ℕ} {x : E} {i : ℤ} {U V : Forms E ℝ p}

theorem pure_differential (hu : PureAt x i U) : PureAt x (i + 1) (differential U) := by
  intro d hd t ht
  cases d using Fin.cases with
  | zero => rfl
  | succ a =>
    have hne : (a.castSucc.val : ℤ) ≠ i := by
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_succ] at hd ⊢
      omega
    have he : Set.EqOn (fun s => U a.castSucc (x, s)) 0 (ordered p) :=
      fun s hs => hu _ hne s hs
    rw [differential_succ, exteriorDerivative, extDerivWithin, fderivWithin_congr' he ht,
      fderivWithin_zero]
    apply ContinuousAlternatingMap.ext
    intro v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

def exterior (z : Space x p) : Space x p := ofForm (smooth_rep z).differential

theorem exterior_ofForm (hu : SmoothSliceAt U x) :
    exterior (ofForm hu) = ofForm hu.differential :=
  (ofForm_eq_iff _ _).mpr (rep_ofForm hu).differential

def d (x : E) (p : ℕ) : Space x p →ₗ[ℝ] Space x p where
  toFun := exterior
  map_add' := by
    intro a b
    obtain ⟨U, hu, rfl⟩ := exists_rep a
    obtain ⟨V, hv, rfl⟩ := exists_rep b
    rw [← ofForm_add, exterior_ofForm, exterior_ofForm, exterior_ofForm, ← ofForm_add]
    exact (ofForm_eq_iff _ _).mpr fun k _ ht =>
      (FrameChange.differential_of_sum (A := U + V) hu hv (fun _ _ _ => rfl) k ht).symm
  map_smul' := by
    intro c a
    obtain ⟨U, hu, rfl⟩ := exists_rep a
    rw [← ofForm_smul, exterior_ofForm, exterior_ofForm, RingHom.id_apply, ← ofForm_smul]
    exact (ofForm_eq_iff _ _).mpr fun k _ ht => differential_smul U c k ht

theorem d_ofForm (hu : SmoothSliceAt U x) :
    d x p (ofForm hu) = ofForm hu.differential :=
  exterior_ofForm hu

theorem d_mem {a : Space x p} (ha : a ∈ part x p i) : d x p a ∈ part x p (i + 1) := by
  obtain ⟨U, hu, rfl⟩ := exists_rep a
  rw [d_ofForm, ofForm_mem]
  exact pure_differential ((ofForm_mem hu).mp ha)

theorem d_square (a : Space x p) : d x p (d x p a) = 0 := by
  obtain ⟨U, hu, rfl⟩ := exists_rep a
  rw [d_ofForm, d_ofForm, ← ofForm_zero x p]
  exact (ofForm_eq_iff _ _).mpr fun k _ ht => FrameChange.differential_twice hu k ht

theorem d_leibniz {a : Space x p} (ha : a ∈ part x p i) (b : Space x p) :
    d x p (a * b) = d x p a * b + koszul i • (a * d x p b) := by
  obtain ⟨U, hu, rfl⟩ := exists_rep a
  obtain ⟨V, hv, rfl⟩ := exists_rep b
  have hi := (ofForm_mem hu).mp ha
  rw [mul_ofForm hu hv hi, d_ofForm, d_ofForm, d_ofForm,
    mul_ofForm _ hv (pure_differential hi), mul_ofForm hu _ hi, koszul_smul_real,
    ← ofForm_smul, ← ofForm_add]
  exact (ofForm_eq_iff _ _).mpr (Projected.differential_product hu hv i)

def dg (x : E) (p : ℕ) : Balanced.Differential (ringGrade x p) where
  toLinearMap := d x p
  degree := d_mem
  square := d_square
  leibniz := d_leibniz

end GlobalResolutions.Kernel.Bar.ScalarSlice
