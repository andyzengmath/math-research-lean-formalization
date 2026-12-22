module

public import Submersion.Interval.Local.Estimates

/-!
# Products of finite blocks and bounded functionals

A single finite sum handles scalar entries, continuous functionals and
whole rows. Its derivative cost depends on the common inner dimension.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local

variable {d p n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {I : Set ℝ} {A B : ℝ}

theorem Bound.add {f g : ℝ → V} (a : Bound I m f A) (b : Bound I m g B) :
    Bound I m (fun t ↦ f t + g t) (A+B) := by
  refine ⟨fun x hx ↦ (a.smooth x hx).add (b.smooth x hx),
    add_nonneg a.jets.1 b.jets.1, ?_⟩
  intro x hx j hj
  rw [iteratedDeriv_fun_add ((a.smooth x hx).of_le (by simp))
    ((b.smooth x hx).of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (a.jets.2 x hx j hj) (b.jets.2 x hx j hj))

theorem Bound.sum {f : Fin p → ℝ → V} (b : 0 ≤ B) (hf : ∀ i, Bound I m (f i) B) :
    Bound I m (fun t ↦ ∑ i, f i t) (p*B) := by
  refine ⟨fun x hx ↦ ContDiffAt.sum (fun i _ ↦ (hf i).smooth x hx), by positivity, ?_⟩
  intro x hx j hj
  rw [iteratedDeriv_fun_sum (fun i _ ↦ ((hf i).smooth x hx).of_le (by simp))]
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ
    (fun i ↦ ‖iteratedDeriv j (f i) x‖) B (fun i _ ↦ (hf i).jets.2 x hx j hj)

def mix (Z : Mat d p) (Y : Fin p → V) (i : Fin d) : V :=
  ∑ j, Z i j • Y j

def productCost (m p : ℕ) (A B : ℝ) := p * (2^m * A * B)

theorem Bound.mix_bound {Z : ℝ → Mat d p} {Y : ℝ → Fin p → V}
    (a : Bound I m Z A) (b : Bound I m Y B) :
    Bound I m (fun t ↦ mix (Z t) (Y t)) (productCost m p A B) := by
  have pa := a.jets.1
  have pb := b.jets.1
  have pos : 0 ≤ 2^m * A * B := by positivity
  refine Bound.pi (mul_nonneg (Nat.cast_nonneg _) pos) fun i ↦ ?_
  exact Bound.sum (f := fun j t ↦ Z t i j • Y t j) pos fun j ↦
    ((a.coord i).coord j).smul (b.coord j)

theorem mix_vec (Z : Mat d p) (y : Fin p → ℝ) (i : Fin d) :
    mix Z y i = ∑ j, Z i j * y j := rfl

theorem mix_add (Z : Mat d p) (y z : Fin p → V) : mix Z (y+z) = mix Z y + mix Z z := by
  funext i
  simp only [mix, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem mix_sub (Z : Mat d p) (y z : Fin p → V) : mix Z (y-z) = mix Z y - mix Z z := by
  funext i
  simp only [mix, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem add_mix (Y Z : Mat d p) (y : Fin p → V) : mix (Y+Z) y = mix Y y + mix Z y := by
  funext i
  simp only [mix, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem mix_smul (Z : Mat d p) (a : ℝ) (y : Fin p → V) :
    mix Z (a • y) = a • mix Z y := by
  funext i
  simp only [mix, Pi.smul_apply, Finset.smul_sum, smul_comm a]

theorem smul_mix (Z : Mat d p) (a : ℝ) (y : Fin p → V) :
    mix (a • Z) y = a • mix Z y := by
  funext i
  simp only [mix, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem mix_assoc (Z : Mat d p) (A : Mat p n) (y : Fin n → V) :
    mix (mix Z A) y = mix Z (mix A y) := by
  funext i
  simp only [mix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul,
    Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

def atVector (X : Rows H d) (u : H) (i : Fin d) := X i u

theorem at_add (X Y : Rows H d) (u : H) :
    atVector (X+Y) u = atVector X u + atVector Y u := rfl

theorem at_sub (X Y : Rows H d) (u : H) :
    atVector (X-Y) u = atVector X u - atVector Y u := rfl

theorem at_smul (a : ℝ) (X : Rows H d) (u : H) :
    atVector (a • X) u = a • atVector X u := rfl

theorem at_mix (Z : Mat d p) (Y : Rows H p) (u : H) :
    atVector (mix Z Y) u = mix Z (atVector Y u) := by
  funext i
  exact map_sum (ContinuousLinearMap.apply ℝ ℝ u) (fun j ↦ Z i j • Y j) Finset.univ

end Submersion.Interval.Local
