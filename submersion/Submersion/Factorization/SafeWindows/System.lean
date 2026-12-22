module

public import Submersion.Factorization.SafeWindows.Crossing
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Controlled gauge equations and endpoint costs

The derivatives in the three error bounds are taken almost everywhere.
The Lipschitz conditions give absolute continuity on subintervals.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submersion.Factorization.SafeWindows

def cost (P Z : ℝ → ℝ) (t : ℝ) := P t ^ 2 + |Z t| * P t

def Bad (P Q Z : ℝ → ℝ) (t : ℝ) := 1 ≤ cost P Z t ∨ 1 ≤ cost Q Z t

def Opposite (P Q Z : ℝ → ℝ) (a b : ℝ) :=
  (1 ≤ cost P Z a ∧ 1 ≤ cost Q Z b) ∨ (1 ≤ cost Q Z a ∧ 1 ≤ cost P Z b)

structure Rates (p q z dp dq dz : ℝ) : Prop where
  left : |dp + 3/2*z*p| ≤ 1/10000
  right : |dq + 3/2*z*q| ≤ 1/10000
  radial : |dz - (p^2 + q^2 - z^2/2)| ≤ 1/10000

structure Controlled (J : Set ℝ) (P Q Z : ℝ → ℝ) : Prop where
  left : LocallyLipschitzOn J P
  right : LocallyLipschitzOn J Q
  radial : ContDiffOn ℝ 1 Z J
  p : ∀ x ∈ J, 0 ≤ P x
  q : ∀ x ∈ J, 0 ≤ Q x
  small : ∀ x ∈ J, min (cost P Z x) (cost Q Z x) ≤ 1/10000
  rates : ∀ᵐ x, x ∈ J → Rates (P x) (Q x) (Z x) (deriv P x) (deriv Q x) (deriv Z x)

def joint (P Q Z : ℝ → ℝ) (x : ℝ) := Z x * (P x + Q x)

variable {J : Set ℝ} {P Q Z : ℝ → ℝ} {a b x : ℝ}

theorem Opposite.bad (o : Opposite P Q Z a b) : Bad P Q Z a ∧ Bad P Q Z b := by
  unfold Opposite at o
  unfold Bad
  tauto

theorem ac_of_local (h : LocallyLipschitzOn J P) (s : uIcc a b ⊆ J) :
    AbsolutelyContinuousOnInterval P a b := by
  obtain ⟨K, l⟩ := (h.mono s).exists_lipschitzOnWith_of_compact isCompact_uIcc
  exact l.absolutelyContinuousOnInterval

theorem Controlled.joint_ac (d : Controlled J P Q Z) (s : uIcc a b ⊆ J) :
    AbsolutelyContinuousOnInterval (joint P Q Z) a b :=
  (d.radial.mono s).absolutelyContinuousOnInterval.fun_mul
    ((ac_of_local d.left s).fun_add (ac_of_local d.right s))

theorem cost_continuous (p : ContinuousOn P J) (z : ContinuousOn Z J) :
    ContinuousOn (cost P Z) J := (p.pow 2).add (z.abs.mul p)

theorem small_other (c : min a b ≤ 1/10000) (high : 1 ≤ a) : b ≤ a := by
  rcases min_le_iff.mp c with l | r <;> linarith

theorem Controlled.meeting (d : Controlled J P Q Z) (le : a ≤ b) (s : Icc a b ⊆ J)
    (o : Opposite P Q Z a b) :
    ∃ t ∈ Icc a b, cost P Z t ≤ 1/10000 ∧ cost Q Z t ≤ 1/10000 := by
  have cp := (cost_continuous d.left.continuousOn d.radial.continuousOn).mono s
  have cq := (cost_continuous d.right.continuousOn d.radial.continuousOn).mono s
  have la := left_mem_Icc.mpr le
  have rb := right_mem_Icc.mpr le
  have eq : ∃ t ∈ Icc a b, cost P Z t = cost Q Z t := by
    rcases o with ⟨pa,qb⟩ | ⟨qa,pb⟩
    · exact isPreconnected_Icc.intermediate_value₂ rb la cp cq
        (small_other (by rw [min_comm]; exact d.small _ (s rb)) qb)
        (small_other (d.small _ (s la)) pa)
    exact isPreconnected_Icc.intermediate_value₂ la rb cp cq
      (small_other (by rw [min_comm]; exact d.small _ (s la)) qa)
      (small_other (d.small _ (s rb)) pb)
  obtain ⟨t, ht, e⟩ := eq
  have c := d.small t (s ht)
  rw [e, min_self] at c
  exact ⟨t, ht, e.trans_le c, c⟩

end Submersion.Factorization.SafeWindows
