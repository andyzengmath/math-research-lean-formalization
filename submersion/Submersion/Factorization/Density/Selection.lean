module

public import Submersion.Factorization.Density.Collars

/-!
# Choose finite pairs before shrinking the radii

At level n the two adjacent pairs have enough zero derivatives to control
the same transition. Only after the radii have been fixed will the pairs
be smoothed on their individual compact regions.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Submersion.Factorization.Density

def tol (n : ℕ) : ℝ := (1/2)^n

theorem tol_pos (n : ℕ) : 0 < tol n := by unfold tol; positivity

def Controlled (n : ℕ) (w : ℝ → ℝ) (v : Two) : Prop :=
  ∀ i x j, j ≤ n → ‖iteratedDeriv j (fun t ↦ w t * v i t) x‖ ≤ tol n

structure Pieces (f : ℝ → ℝ) where
  s : ContDiff ℝ ∞ f
  c : HasCompactSupport f
  v : ℕ → Two
  reg : ∀ (n : ℕ) i, ContDiff ℝ (↑(n+1+(n+1))) (v n i)
  eq : ∀ n, energy (v n) = f
  R : Radii
  inner : ∀ n, Controlled n
    (fun t ↦ 1 - sin (phase (level s c n) (R.r n) t)) (v n)
  outer : ∀ n, Controlled n
    (fun t ↦ cos (phase (level s c n) (R.r n) t)) (v (n+1))

variable {f : ℝ → ℝ}

theorem pieces (s : ContDiff ℝ ∞ f) (c : HasCompactSupport f) (pairs : FinitePairs f) :
    Nonempty (Pieces f) := by
  choose v reg eval using fun n : ℕ ↦ pairs (n+1+(n+1))
  have eq (n) : energy (v n) = f := (funext (eval n)).symm
  have trunc (n k : ℕ) (le : n ≤ k) (w : ℝ → ℝ) (sw : ContDiff ℝ ∞ w)
      (hw : w (π/2) = 0) :
      ∀ᶠ r in 𝓝[>] (0:ℝ), Controlled n (fun t ↦ w (phase (level s c n) r t)) (v k) := by
    have cv (i) : ContDiff ℝ (↑(n+1+(n+1))) (v k i) :=
      (reg k i).of_le (by exact_mod_cast (by omega : n+1+(n+1) ≤ k+1+(k+1)))
    apply eventually_all.mpr
    intro i
    exact small_product (level s c n) (cv i) (fun x hx ↦
      jets cv (by rw [eq]; exact hx) i) sw hw (tol_pos n)
  have choose_radius (n : ℕ) : ∃ b : ℝ, 0 < b ∧ ∀ r ∈ Ioc 0 b,
      Controlled n (fun t ↦ 1 - sin (phase (level s c n) r t)) (v n) ∧
      Controlled n (fun t ↦ cos (phase (level s c n) r t)) (v (n+1)) := by
    have a := trunc n n le_rfl (fun t ↦ 1 - sin t) (contDiff_const.sub contDiff_sin)
      (by simp)
    have b := trunc n (n+1) (by omega) cos contDiff_cos cos_pi_div_two
    obtain ⟨r, p, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (a.and b)
    exact ⟨r, p, fun _ hr ↦ h hr⟩
  choose b p h using choose_radius
  obtain ⟨R, sub⟩ := Radii.subordinate (fun n ↦ b n.pred) (fun n ↦ p n.pred)
  have chosen (n) := h n (R.r n) ⟨R.pos n, sub n⟩
  exact ⟨⟨s, c, v, reg, eq, R, fun n ↦ (chosen n).1, fun n ↦ (chosen n).2⟩⟩

end Submersion.Factorization.Density
