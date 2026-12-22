module

public import Submersion.Interval.Local.Products
public import Mathlib.Tactic.Abel

/-!
# Lifting a factorization of the polynomial remainder block

The two input transfers preserve the product and the image separately.
No reciprocal of h is used, so every statement includes the fibers at
the real roots and arbitrary drops in rank.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {d p : ℕ}

def col (C : Mat d p) (j : Fin p) (i : Fin d) := C i j

theorem col_mix (C : Mat d p) (A : Mat p p) (j : Fin p) :
    col (mix C A) j = mix C (col A j) := by
  funext i
  simp only [col, mix, Finset.sum_apply, Pi.smul_apply]

/-- Factors for all input columns of the auxiliary block. -/
structure BlockFrame (h : ℝ) (Z : Mat d p) (Y : Rows H p) (W : Rows H d)
    (A : Mat p p) (C : Mat d p) (G : Mat p p) (L : Rows H p) : Prop where
  top : ∀ e w, mix A (mix G e + atVector L w) = h • e + atVector Y w
  bottom : ∀ e w, mix C (mix G e + atVector L w) = mix Z e + atVector W w
  image : ∀ j, ∃ e w, col A j = h • e + atVector Y w ∧ col C j = mix Z e + atVector W w

def remainder (W : Rows H d) (Z U : Mat d p) (V Y₀ : Rows H p) :=
  W - mix Z V - mix U Y₀

variable {h : ℝ} {Z U Z₀ : Mat d p} {Y V Y₀ : Rows H p} {W : Rows H d}
  {A G : Mat p p} {C : Mat d p} {L : Rows H p}

theorem equation (com : Compatible h Z Y W) : h • W = mix Z Y := by
  funext i
  apply ContinuousLinearMap.ext
  intro w
  change atVector (h • W) w i = atVector (mix Z Y) w i
  rw [at_smul, at_mix]
  exact com w i

theorem compatible_remainder (z : Z = h • U + Z₀) (y : Y = h • V + Y₀)
    (com : Compatible h Z Y W) : Compatible h Z₀ Y₀ (remainder W Z U V Y₀) := by
  have eq : h • remainder W Z U V Y₀ = mix Z₀ Y₀ := by
    rw [remainder, smul_sub, smul_sub, equation com, y, mix_add, mix_smul, add_sub_cancel_left,
      z, add_mix, smul_mix, add_sub_cancel_left]
  intro w i
  have e := congrArg (fun X ↦ atVector X w) eq
  rw [at_smul, at_mix] at e
  exact congrFun e i

theorem transport (z : Z = h • U + Z₀) (y : Y = h • V + Y₀)
    (frame : BlockFrame h Z₀ Y₀ (remainder W Z U V Y₀) A C G L) :
    Reduction h Z Y W A (C + mix U A) (mix G V + L) := by
  have top (w : H) : mix A (atVector (mix G V + L) w) = atVector Y w := by
    rw [at_add, at_mix, frame.top, y, at_add, at_smul]
  have bot (w : H) : mix (C + mix U A) (atVector (mix G V + L) w) = atVector W w := by
    rw [add_mix, mix_assoc, top, at_add, at_mix, frame.bottom, remainder, at_sub, at_sub,
      at_mix, at_mix, y, at_add, at_smul, z, add_mix, smul_mix, mix_add, mix_smul]
    abel
  refine ⟨fun w i ↦ (congrFun (top w) i).symm, fun w i ↦ (congrFun (bot w) i).symm, ?_⟩
  intro j
  obtain ⟨e, w, a, c⟩ := frame.image j
  have l : col A j = h • (e - atVector V w) + atVector Y w := by
    rw [a, smul_sub, y, at_add, at_smul]
    abel
  have r : col (C + mix U A) j = mix Z (e - atVector V w) + atVector W w := by
    change col C j + col (mix U A) j = _
    rw [col_mix, c, a, remainder, at_sub, at_sub, at_mix, at_mix,
      mix_add, mix_smul, mix_sub, z]
    simp only [add_mix, smul_mix]
    abel
  exact ⟨_, w, fun i ↦ congrFun l i, fun i ↦ congrFun r i⟩

end Submersion.Interval.Local
