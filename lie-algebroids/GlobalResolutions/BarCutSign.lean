module

public import GlobalResolutions.BarBoundary
public import GlobalResolutions.BarCutSeries
public import GlobalResolutions.BarPlain

@[expose] public section

/-!
# Suspension signs on the ordered cut products and faces

Unsuspending the original morphisms contributes `bare m`. The binary
bar operation contributes the front output degree t, and the raw cup
product moves its internal degree t − p past the back q-form.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar

variable {k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

section Cuts

variable (p q : ℕ) (m : Fin k → ℤ)

private theorem cut_product_sign (a : Fin (k + 1)) (j : Counts (k - a.val))
    (l : Counts a.val) (u v : A) :
    let b := frontDegrees m a
    let c := backDegrees m a
    let t := outputDegree b
    (-1 : ℝ) ^ cutSign m a p q •
        (((-1 : ℝ) ^ chi j b • u) * ((-1 : ℝ) ^ chi l c • v)) =
      (-1 : ℝ) ^ (bare m + t + (t - p) * q) •
        (((-1 : ℝ) ^ inserted b j • u) * ((-1 : ℝ) ^ inserted c l • v)) := by
  have he := cutSign_eq m a p q j l
  dsimp only at he ⊢
  rw [outputDegree_eq] at he
  have hz : (-1 : ℝ) ≠ 0 := by simp
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← zpow_add₀ hz]
  congr 2
  omega

variable (f : Input k → Forms E A (p + q))

/-- The cut product of the two suspended subwords in their original order. -/
theorem cutTerm_eq_suspended (u : Cut k) (x : E) :
    let t := outputDegree (frontDegrees m u.index)
    cutTerm p q m f u x = (-1 : ℝ) ^ (bare m + t + (t - p) * q) •
      (suspendedWord (frontDegrees m u.index) (cutFront p q f u.index) u.pair.1.val x *
       suspendedWord (backDegrees m u.index) (cutBack p q f u.index) u.pair.2.val x) := by
  simp only [cutTerm, word_eq_plain, suspendedWord]
  exact cut_product_sign p q m u.index u.pair.1.val u.pair.2.val _ _

/-- The same sign for each pair of homogeneous assignments. -/
theorem cutExpanded_eq_suspended (z : CutExpansion p q k) (x : E) :
    let t := outputDegree (frontDegrees m z.1.index)
    cutExpanded p q m f z x = (-1 : ℝ) ^ (bare m + t + (t - p) * q) •
      (suspendedExpanded (frontDegrees m z.1.index) (cutFront p q f z.1.index)
         ⟨z.1.pair.1.val, z.2.1⟩ x *
       suspendedExpanded (backDegrees m z.1.index) (cutBack p q f z.1.index)
         ⟨z.1.pair.2.val, z.2.2⟩ x) := by
  simp only [cutExpanded, expanded_eq_plain, suspendedExpanded]
  exact cut_product_sign p q m z.1.index z.1.pair.1.val z.1.pair.2.val _ _

end Cuts

variable {p : ℕ} (m : Fin k → ℤ) (f : Input k → Forms E A (p + 1))

private theorem face_sign (i : ℕ) (u : A) :
    (-1 : ℝ) ^ i • u =
      (-1 : ℝ) ^ (bare m + (i : ℤ)) • ((-1 : ℝ) ^ bare m • u) := by
  have hz : (-1 : ℝ) ≠ 0 := by simp
  rw [smul_smul, add_comm (bare m), zpow_add₀ hz, zpow_natCast, mul_assoc, ← mul_zpow]
  simp

/-- Unsuspending the whole morphism word leaves the oriented face coefficient. -/
theorem faceTerm_eq_suspended (z : Fin (p + 2) × Counts k) (x : E) :
    faceTerm m f z x = (-1 : ℝ) ^ (bare m + (z.1.val : ℤ)) •
      suspendedWord m (faceInput f z.1) z.2 x := by
  rw [faceTerm, suspendedWord_eq, face_sign]

theorem faceExpanded_eq_suspended (z : Fin (p + 2) × ExpansionIndex p k) (x : E) :
    faceExpanded m f z x = (-1 : ℝ) ^ (bare m + (z.1.val : ℤ)) •
      suspendedExpanded m (faceInput f z.1) z.2 x := by
  rw [faceExpanded, suspendedExpanded_eq, face_sign]

end GlobalResolutions.Kernel.Bar
