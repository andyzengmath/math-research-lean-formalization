module

public import Submersion.PowerIdeal.Radial

/-!
# Finite coordinate jets on smooth functions

Each ordered partial derivative is an evaluation of the Fréchet derivative.
In particular, the coefficient functions produced by radial division
are flat at a point where the original function is flat.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.PowerIdeal

theorem reg (f : Ring) : ContDiff ℝ ∞ f.val := f.property

def scalar (a : ℝ) : Ring :=
  ⟨fun _ ↦ a, show ContDiff ℝ ∞ (fun _ : Space ↦ a) from contDiff_const⟩

def D (i : Fin 3) (f : Ring) : Ring := ⟨diff i f.val, diff_smooth (reg f) i⟩

def Flat (p : Space) (f : Ring) : Prop := ∀ w, jet w f.val p = 0

def Vanish (p : Space) (k : ℕ) (f : Ring) : Prop :=
  ∀ w : List (Fin 3), w.length < k → jet w f.val p = 0

theorem jet_directions (w : List (Fin 3)) :
    ∃ v : Fin w.length → Space, ∀ (f : Ring) (p : Space),
      jet w f.val p = iteratedFDeriv ℝ w.length f.val p v := by
  induction w with
  | nil => exact ⟨Fin.elim0, fun _ _ ↦ (iteratedFDeriv_zero_apply _).symm⟩
  | cons i w ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨Fin.snoc v (basis i), fun f p ↦ ?_⟩
    change jet w (D i f).val p = iteratedFDeriv ℝ (w.length+1) f.val p _
    rw [hv, iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
    let L := ContinuousLinearMap.apply ℝ ℝ (basis i)
    have s : ContDiff ℝ ∞ (fderiv ℝ f.val) := (reg f).fderiv_right (by simp)
    change iteratedFDeriv ℝ w.length (L ∘ fderiv ℝ f.val) p v = _
    rw [L.iteratedFDeriv_comp_left s.contDiffAt (by simp)]
    rfl

theorem flat_of_frechet {p : Space} {f : Ring}
    (h : ∀ k, iteratedFDeriv ℝ k f.val p = 0) : Flat p f := by
  intro w
  obtain ⟨v, e⟩ := jet_directions w
  rw [e, h]
  rfl

theorem D_add (i : Fin 3) (f g : Ring) : D i (f+g) = D i f + D i g := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (f.val + g.val) x (basis i) = _
  rw [fderiv_add ((reg f).differentiable (by simp) x) ((reg g).differentiable (by simp) x)]
  rfl

theorem D_mul (i : Fin 3) (f g : Ring) : D i (f*g) = f * D i g + g * D i f := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (f.val * g.val) x (basis i) = _
  rw [fderiv_mul ((reg f).differentiable (by simp) x) ((reg g).differentiable (by simp) x)]
  rfl

theorem jet_add (w : List (Fin 3)) (f g : Ring) (p : Space) :
    jet w (f+g).val p = jet w f.val p + jet w g.val p := by
  induction w generalizing f g with
  | nil => rfl
  | cons i w ih =>
    change jet w (D i (f+g)).val p = _
    rw [D_add]
    exact ih _ _

theorem jet_sub (w : List (Fin 3)) (f g : Ring) (p : Space) :
    jet w (f-g).val p = jet w f.val p - jet w g.val p := by
  rw [eq_sub_iff_add_eq, ← jet_add, sub_add_cancel]

theorem jet_scalar (w : List (Fin 3)) (a : ℝ) (f : Ring) (p : Space) :
    jet w (scalar a * f).val p = a * jet w f.val p := by
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    have e : D i (scalar a * f) = scalar a * D i f := by
      apply Subtype.ext
      funext x
      change fderiv ℝ (fun t ↦ a * f.val t) x (basis i) = _
      rw [fderiv_const_mul ((reg f).differentiable (by simp) x)]
      rfl
    change jet w (D i (scalar a * f)).val p = _
    rw [e]
    exact ih _

variable {p : Space} {f g : Ring}

theorem flat_zero (p : Space) : Flat p 0 := by
  intro w
  have e := jet_add w 0 0 p
  rw [zero_add] at e
  exact (add_left_cancel (e.symm.trans (add_zero _).symm))

theorem Flat.add (a : Flat p f) (b : Flat p g) : Flat p (f+g) := by
  intro w
  rw [jet_add, a w, b w, add_zero]

theorem Flat.diff (h : Flat p f) (i : Fin 3) : Flat p (D i f) :=
  fun w ↦ h (i :: w)

theorem Flat.mul (h : Flat p f) (g : Ring) : Flat p (f*g) := by
  intro w
  induction w generalizing f g with
  | nil =>
    change jet [] f.val p * g.val p = 0
    rw [h [], zero_mul]
  | cons i w ih =>
    change jet w (D i (f*g)).val p = 0
    rw [D_mul, jet_add, mul_comm g, ih h, ih (h.diff i), add_zero]

theorem Flat.sum_three {u : Fin 3 → Ring} (h : ∀ i, Flat p (u i)) :
    Flat p (∑ i, u i) := by
  rw [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

end Submersion.PowerIdeal
