module

public import Submersion.Factorization.GramJets.Alignment
public import Submersion.Factorization.GramJets.Remainders
public import Submersion.Interval.Monic.Reciprocal

/-!
# Canceling a conjugate pair without adding columns

Reduction modulo the common quadratic makes the residues isotropic.
A single orthogonal change of coordinates aligns all rows. Each row
then contains the same real linear matrix factor whose square norm is
the desired quadratic.
-/

@[expose] public section

noncomputable section

namespace Submersion.Factorization.GramJets

open Submersion.Interval.Local Submersion.Interval.Local.Rational

open scoped InnerProductSpace

def PolyMatrix {ι : Type} (M : ℝ → ι → ι → ℝ) :=
  ∀ i j, Scalar (fun t ↦ M t i j)

def HasGram (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} (M : ℝ → ι → ι → ℝ) :=
  ∃ f : ι → ℝ → V, (∀ i, VectorPoly (f i)) ∧
    ∀ t i j, ⟪f i t, f j t⟫_ℝ = M t i j

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type} {M : ℝ → ι → ι → ℝ} {z β : ℝ}
  {F G : ι → ℝ → Twin E} {A B : ι → Twin E}

theorem isotropic_residue (p : PolyMatrix M) (hf : ∀ i, VectorPoly (F i))
    (hg : ∀ i, VectorPoly (G i))
    (d : ∀ i t, F i t = quad z β t • G i t + (A i + (t-z) • B i))
    (eq : ∀ t i j, ⟪F i t, F j t⟫_ℝ = quad z β t * M t i j) :
    Isotropic A (fun i ↦ β • B i) := by
  have residue (i j) :
      ⟪A i, A j⟫_ℝ - β^2 * ⟪B i, B j⟫_ℝ = 0 ∧
      ⟪A i, B j⟫_ℝ + ⟪B i, A j⟫_ℝ = 0 := by
    have low := (VectorPoly.const (A i)).add ((Scalar.shift z).vector (B i))
    have q := (((hg i).inner (hf j)).add (low.inner (hg j))).add (Scalar.const ⟪B i, B j⟫_ℝ)
    apply affine_zero (β := β) (z := z) ((p i j).sub q)
    intro t
    rw [mul_sub, ← eq t i j, d i t, d j t]
    simp only [quad, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring
  constructor
  · intro i j
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq]
    exact sub_eq_zero.mp (residue i j).1
  intro i j
  rw [real_inner_smul_right, real_inner_smul_left, ← mul_add, (residue i j).2, mul_zero]

def rotateFactor (x β : ℝ) (u : Twin E) := x • u + β • turn E u

theorem factor_inner (x β : ℝ) (u v : Twin E) :
    ⟪rotateFactor x β u, rotateFactor x β v⟫_ℝ = (x^2+β^2) * ⟪u, v⟫_ℝ := by
  simp only [rotateFactor, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, turn_pair]
  rw [turn_inner u v]
  ring

theorem HasGram.cancel_quad [Fintype ι] (p : PolyMatrix M) (pos : 0 < β)
    (h : HasGram (Twin E) (fun t i j ↦ quad z β t * M t i j)) :
    HasGram (Twin E) M := by
  obtain ⟨F, hf, eq⟩ := h
  choose G A B hg d using fun i ↦ (hf i).modulo z β
  obtain ⟨R, e⟩ := (isotropic_residue p hf hg d eq).align Finset.univ
  let U := fun i t ↦ rotateFactor (t-z) (-β) (R (G i t)) + R (B i)
  have poly (i) : VectorPoly (U i) := by
    have g := (hg i).map R.toLinearEquiv.toLinearMap
    exact ((g.smul (Scalar.shift z)).add ((g.map (turn E)).smul (Scalar.const (-β)))).add
      (.const (R (B i)))
  have id (i t) : R (F i t) = rotateFactor (t-z) β (U i t) := by
    have a : R (A i) = β • turn E (R (B i)) := by
      simpa only [map_smul] using e i (Finset.mem_univ _)
    rw [d i t]
    simp only [U, rotateFactor, quad, map_add, map_smul, twice, a]
    module
  refine ⟨U, poly, fun t i j ↦ ?_⟩
  have l := R.inner_map_map (F i t) (F j t)
  rw [id, id, factor_inner, eq] at l
  exact mul_left_cancel₀ (quad_pos z pos t).ne' l

end Submersion.Factorization.GramJets
