module

public import Submersion.Evaluation
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Ordered directional derivatives of smooth representatives

The order may be permuted. Each list is evaluated by an actual
Fréchet derivative, which also proves locality at a point.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth (f : Smooth E) : ContDiff ℝ ∞ f.val := f.property

def D (v : E) (f : Smooth E) : Smooth E :=
  ⟨fun x ↦ fderiv ℝ f.val x v,
    show ContDiff ℝ ∞ (fun x ↦ fderiv ℝ f.val x v) from
      ((smooth f).fderiv_right (by simp)).clm_apply contDiff_const⟩

def jet : List E → Smooth E → Smooth E
  | [], f => f
  | v :: w, f => jet w (D v f)

theorem D_add (v : E) (f g : Smooth E) : D v (f+g) = D v f + D v g := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (f.val + g.val) x v = _
  rw [fderiv_add ((smooth f).differentiable (by simp) x)
    ((smooth g).differentiable (by simp) x)]
  rfl

theorem D_mul (v : E) (f g : Smooth E) : D v (f*g) = f * D v g + g * D v f := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (f.val * g.val) x v = _
  rw [fderiv_mul ((smooth f).differentiable (by simp) x)
    ((smooth g).differentiable (by simp) x)]
  rfl

theorem jet_add (w : List E) (f g : Smooth E) : jet w (f+g) = jet w f + jet w g := by
  induction w generalizing f g with
  | nil => rfl
  | cons v w ih => rw [jet, jet, jet, D_add, ih]

theorem jet_zero (w : List E) : jet w (0 : Smooth E) = 0 := by
  have h := jet_add w 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem second (v w : E) (f : Smooth E) (x : E) :
    (D v (D w f)).val x = fderiv ℝ (fderiv ℝ f.val) x v w := by
  let L := ContinuousLinearMap.apply ℝ ℝ w
  have s := (smooth f).fderiv_right (show ∞+1 ≤ ∞ by simp)
  change fderiv ℝ (L ∘ fderiv ℝ f.val) x v = _
  rw [(L.hasFDerivAt.comp x ((s.differentiable (by simp) x).hasFDerivAt)).fderiv]
  rfl

theorem commute (v w : E) (f : Smooth E) : D v (D w f) = D w (D v f) := by
  apply Subtype.ext
  funext x
  rw [second, second]
  exact (smooth f).contDiffAt.isSymmSndFDerivAt (by simp) _ _

theorem jet_perm {w u : List E} (p : w.Perm u) (f : Smooth E) : jet w f = jet u f := by
  induction p generalizing f with
  | nil => rfl
  | cons v _ ih => exact ih (D v f)
  | swap v t w => rw [jet, jet, jet, jet, commute]
  | trans _ _ a b => exact (a f).trans (b f)

theorem jet_D (w : List E) (v : E) (f : Smooth E) : jet w (D v f) = D v (jet w f) := by
  induction w generalizing f with
  | nil => rfl
  | cons t w ih => rw [jet, jet, commute, ih]

theorem derivative_last (n : ℕ) (f : Smooth E) (x : E)
    (v : Fin n → E) (a : E) :
    iteratedFDeriv ℝ n (D a f).val x v =
      iteratedFDeriv ℝ (n+1) f.val x (Fin.snoc v a) := by
  rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  let L := ContinuousLinearMap.apply ℝ ℝ a
  have s : ContDiff ℝ ∞ (fderiv ℝ f.val) := (smooth f).fderiv_right (by simp)
  change iteratedFDeriv ℝ n (L ∘ fderiv ℝ f.val) x v = _
  rw [L.iteratedFDeriv_comp_left s.contDiffAt (by simp)]
  rfl

theorem directions (w : List E) :
    ∃ v : Fin w.length → E, ∀ (f : Smooth E) (x : E),
      (jet w f).val x = iteratedFDeriv ℝ w.length f.val x v := by
  induction w with
  | nil => exact ⟨Fin.elim0, fun _ _ ↦ (iteratedFDeriv_zero_apply _).symm⟩
  | cons a w ih =>
    obtain ⟨v, e⟩ := ih
    exact ⟨Fin.snoc v a, fun f x ↦ (e (D a f) x).trans (derivative_last w.length f x v a)⟩

theorem jet_eq {x : E} {f g : Smooth E} (h : f.val =ᶠ[𝓝 x] g.val) (w : List E) :
    (jet w f).val x = (jet w g).val x := by
  obtain ⟨v, e⟩ := directions w
  rw [e, e, (h.iteratedFDeriv ℝ w.length).eq_of_nhds]

end Submersion.Formal
