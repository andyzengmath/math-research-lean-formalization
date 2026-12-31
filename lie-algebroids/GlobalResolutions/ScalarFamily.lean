module

public import GlobalResolutions.ScalarSlicePoint
public import GlobalResolutions.BarMarked
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

@[expose] public section

/-!
# Jointly smooth relative scalar forms

We take the image of all joint representatives in the product of the
slice algebras. Closure under multiplication uses a finite sum over
the ordinary degrees of the left factor.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    {p : ℕ} {U V : Forms E ℝ p}

/-- The values of one joint representative at all parameters. -/
def values (hu : SmoothForms P U) (x : P) : ScalarSlice.Space x.val p :=
  ScalarSlice.ofForm (hu.slice x.property)

def subspace (P : Set E) (p : ℕ) :
    Submodule ℝ (∀ x : P, ScalarSlice.Space x.val p) where
  carrier := {z | ∃ (U : Forms E ℝ p) (hu : SmoothForms P U), values hu = z}
  zero_mem' := ⟨0, smoothForms_zero, rfl⟩
  add_mem' := by
    rintro _ _ ⟨U, hu, rfl⟩ ⟨V, hv, rfl⟩
    exact ⟨U + V, hu.add hv, rfl⟩
  smul_mem' := by
    rintro c _ ⟨U, hu, rfl⟩
    exact ⟨c • U, hu.smul c, rfl⟩

theorem values_mul (hu : SmoothForms P U) (hv : SmoothForms P V) :
    values hu * values hv =
      ∑ a : Fin (p + 1), values ((hu.isolate a.val).product hv a.val) := by
  funext x
  rw [Finset.sum_apply]
  exact ScalarSlice.mul_sum (hu.slice x.property) (hv.slice x.property)

theorem values_constant (P : Set E) (p : ℕ) (c : ℝ) :
    algebraMap ℝ (∀ x : P, ScalarSlice.Space x.val p) c =
      values (p := p) (smoothForms_constantForm P c) :=
  funext fun x => ScalarSlice.algebraMap_eq x.val p c

def subalgebra (P : Set E) (p : ℕ) :
    Subalgebra ℝ (∀ x : P, ScalarSlice.Space x.val p) where
  carrier := subspace P p
  zero_mem' := (subspace P p).zero_mem
  add_mem' := (subspace P p).add_mem
  one_mem' := ⟨constantForm E p 1, smoothForms_constantForm P 1, rfl⟩
  algebraMap_mem' c :=
    ⟨constantForm E p c, smoothForms_constantForm P c, (values_constant P p c).symm⟩
  mul_mem' := by
    rintro _ _ ⟨U, hu, rfl⟩ ⟨V, hv, rfl⟩
    rw [values_mul hu hv]
    exact (subspace P p).sum_mem fun a _ => ⟨_, (hu.isolate a.val).product hv a.val, rfl⟩

/-- Restricted scalar forms with joint local extensions up to the corners. -/
def Space (P : Set E) (p : ℕ) := ↥(subalgebra P p)

instance instRing : Ring (Space P p) := inferInstanceAs (Ring ↥(subalgebra P p))

instance instAlgebra : Algebra ℝ (Space P p) :=
  inferInstanceAs (Algebra ℝ ↥(subalgebra P p))

def atParam (x : P) (p : ℕ) : Space P p →ₐ[ℝ] ScalarSlice.Space x.val p :=
  (Pi.evalAlgHom ℝ (fun y : P => ScalarSlice.Space y.val p) x).comp (subalgebra P p).val

@[ext]
theorem ext {a b : Space P p} (h : ∀ x : P, atParam x p a = atParam x p b) : a = b :=
  Subtype.ext (funext h)

def ofForm (hu : SmoothForms P U) : Space P p :=
  (⟨values hu, U, hu, rfl⟩ : ↥(subalgebra P p))

theorem atParam_ofForm (hu : SmoothForms P U) (x : P) :
    atParam x p (ofForm hu) = ScalarSlice.ofForm (hu.slice x.property) := rfl

theorem exists_rep (a : Space P p) :
    ∃ (U : Forms E ℝ p) (hu : SmoothForms P U), ofForm hu = a := by
  obtain ⟨U, hu, he⟩ := (a : ↥(subalgebra P p)).property
  exact ⟨U, hu, Subtype.ext he⟩

theorem ofForm_eq_iff (hu : SmoothForms P U) (hv : SmoothForms P V) :
    ofForm hu = ofForm hv ↔ ∀ x ∈ P, Projected.EqOnSlice x U V := by
  constructor
  · exact fun h x hx => (ScalarSlice.ofForm_eq_iff (hu.slice hx) (hv.slice hx)).mp
      (congrArg (atParam ⟨x, hx⟩ p) h)
  · exact fun h => ext fun x => (ScalarSlice.ofForm_eq_iff (hu.slice x.property)
      (hv.slice x.property)).mpr (h x x.property)

theorem ofForm_zero (P : Set E) (p : ℕ) :
    ofForm (P := P) (U := (0 : Forms E ℝ p)) smoothForms_zero = 0 := rfl

theorem ofForm_add (hu : SmoothForms P U) (hv : SmoothForms P V) :
    ofForm (hu.add hv) = ofForm hu + ofForm hv := rfl

theorem ofForm_smul (hu : SmoothForms P U) (c : ℝ) :
    ofForm (hu.smul c) = c • ofForm hu := rfl

theorem algebraMap_eq (P : Set E) (p : ℕ) (c : ℝ) :
    algebraMap ℝ (Space P p) c = ofForm (smoothForms_constantForm P c) :=
  Subtype.ext (values_constant P p c)

theorem mul_ofForm {i : ℤ} (hu : SmoothForms P U) (hv : SmoothForms P V)
    (hi : ∀ x ∈ P, ScalarSlice.PureAt x i U) :
    ofForm hu * ofForm hv = ofForm (hu.product hv i) :=
  ext fun x => ScalarSlice.mul_ofForm (hu.slice x.property) (hv.slice x.property)
    (hi x x.property)

theorem mul_sum (hu : SmoothForms P U) (hv : SmoothForms P V) :
    ofForm hu * ofForm hv =
      ∑ a : Fin (p + 1), ofForm ((hu.isolate a.val).product hv a.val) := by
  apply ext
  intro x
  rw [map_sum, map_mul]
  exact ScalarSlice.mul_sum (hu.slice x.property) (hv.slice x.property)

end GlobalResolutions.Kernel.Bar.ScalarFamily
