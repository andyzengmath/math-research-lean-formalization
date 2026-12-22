module

public import Submersion.PowerIdeal.Graded.Arrays
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Ordered partial derivatives in the local polynomial model

Mixed coordinate derivatives commute. In a derivative of a product
by one translated coordinate, exactly the occurrences of that coordinate
contribute at the center.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.PowerIdeal.Graded

variable {p : Space} {f g : Ring}

theorem jet_near (eq : f.val =ᶠ[𝓝 p] g.val) (w : List (Fin 3)) :
    jet w f.val p = jet w g.val p := by
  obtain ⟨v, h⟩ := jet_directions w
  rw [h, h, (eq.iteratedFDeriv ℝ w.length).eq_of_nhds]

private theorem second (i j : Fin 3) (f : Ring) (x : Space) :
    (D i (D j f)).val x = fderiv ℝ (fderiv ℝ f.val) x (basis i) (basis j) := by
  let L := ContinuousLinearMap.apply ℝ ℝ (basis j)
  have s : ContDiff ℝ ∞ (fderiv ℝ f.val) := (reg f).fderiv_right (by simp)
  change fderiv ℝ (L ∘ fderiv ℝ f.val) x (basis i) = _
  rw [(L.hasFDerivAt.comp x ((s.differentiable (by simp) x).hasFDerivAt)).fderiv]
  rfl

theorem commute (i j : Fin 3) (f : Ring) : D i (D j f) = D j (D i f) := by
  apply Subtype.ext
  funext x
  rw [second, second]
  exact (reg f).contDiffAt.isSymmSndFDerivAt (by simp) _ _

theorem jet_perm {w v : List (Fin 3)} (perm : w.Perm v) (f : Ring) (p : Space) :
    jet w f.val p = jet v f.val p := by
  induction perm generalizing f with
  | nil => rfl
  | cons i _ ih => exact ih (D i f)
  | swap i j w =>
    change jet w (D i (D j f)).val p = jet w (D j (D i f)).val p
    rw [commute]
  | trans _ _ a b => exact (a f).trans (b f)

theorem diff_coord (p : Space) (i j : Fin 3) :
    D j (displacement p i) = if i = j then 1 else 0 := by
  apply Subtype.ext
  funext x
  let L : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  change fderiv ℝ (fun y ↦ L y - p i) x (basis j) = _
  rw [fderiv_sub_const, L.fderiv]
  change basis j i = _
  by_cases e : i = j
  · simp [basis, EuclideanSpace.basisFun_apply, EuclideanSpace.single, e]
  · simp [basis, EuclideanSpace.basisFun_apply, EuclideanSpace.single, e]

private theorem replace_letter {i : Fin 3} {w : List (Fin 3)} (pos : 0 < w.count i) :
    (i :: w.erase i).Perm w := by
  apply List.perm_iff_count.mpr
  intro j
  by_cases h : i = j
  · subst j
    rw [List.count_cons_self, List.count_erase_self]
    omega
  · rw [List.count_cons_of_ne h, List.count_erase_of_ne (Ne.symm h)]

theorem jet_coordinate (p : Space) (i : Fin 3) (w : List (Fin 3)) (f : Ring) :
    jet w (displacement p i * f).val p =
      (w.count i : ℝ) * jet (w.erase i) f.val p := by
  induction w generalizing f with
  | nil =>
    change (p i - p i) * f.val p = _
    simp
  | cons j w ih =>
    change jet w (D j (displacement p i * f)).val p = _
    rw [D_mul, diff_coord, jet_add, ih]
    by_cases e : j = i
    · subst j
      rw [ite_eq_left rfl, mul_one, List.count_cons_self, List.erase_cons_head, Nat.cast_succ]
      by_cases hi : w.count i = 0
      · simp [hi]
      have h : jet (w.erase i) (D i f).val p = jet w f.val p :=
        jet_perm (replace_letter (Nat.pos_of_ne_zero hi)) f p
      rw [h, add_mul, one_mul]
    · rw [ite_eq_right (Ne.symm e), mul_zero, flat_zero _ _, add_zero,
        List.count_cons_of_ne e, List.erase_cons_tail (by simp [e])]
      rfl

end Submersion.PowerIdeal.Graded
