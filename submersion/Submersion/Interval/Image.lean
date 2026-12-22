module

public import Submersion.Interval.Frames
public import Submersion.Factorization.Squares
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The smooth image-factor assertion

For a Hilbert domain and finite output, use the tuple of bounded linear
functionals given by the rows. The finite product topology is the topology
of the Hilbert–Schmidt norm. The bounds use the Euclidean sum of the row
norms explicitly, and the Frobenius norm for the left factor.
-/

@[expose] public section

noncomputable section

open Module Set
open scoped ContDiff

namespace Submersion.Interval

abbrev Rows (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (d : ℕ) :=
  Fin d → H →L[ℝ] ℝ

abbrev Mat (d n : ℕ) := Fin d → Fin n → ℝ

def inputDomain : Set ℝ := Ioo (-2) 2
def factorDomain : Set ℝ := Ioo (-9/8) (9/8)

variable {d n : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

def hsNorm (X : Rows H d) : ℝ := √(∑ i, ‖X i‖ ^ 2)

def frobenius (C : Mat d n) : ℝ := √(∑ i, ∑ j, (C i j) ^ 2)

def rowRank (X : Rows H d) : ℕ :=
  finrank ℝ (LinearMap.range (ContinuousLinearMap.pi X).toLinearMap)

theorem rank_le (X : Rows H d) : rowRank X ≤ d := by
  exact (Submodule.finrank_le (LinearMap.range (ContinuousLinearMap.pi X).toLinearMap)).trans
    (by simp)

/-- The range condition is imposed on every individual column at every
point. It includes all rank drops. -/
structure ImageFrame (U : Set ℝ) (X : ℝ → Rows H d) (C : ℝ → Mat d n)
    (L : ℝ → Rows H n) : Prop where
  left : ContDiffOn ℝ ∞ C U
  right : ContDiffOn ℝ ∞ L U
  product : ∀ t ∈ U, ∀ v i, X t i v = ∑ j, C t i j * L t j v
  image : ∀ t ∈ U, ∀ j, ∃ v : H, ∀ i, C t i j = X t i v

/-- A bound on the maximum of all the indicated derivative suprema. -/
def JetBound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (size : V → ℝ) (u : ℝ → V) (I : Set ℝ) (m : ℕ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ x ∈ I, ∀ k ≤ m, size (iteratedDeriv k u x) ≤ B

/-- Theorem 3 at a given rank bound. The input loss R and constant K are
chosen before the Hilbert space and the input. Each selected pair works
for every upper bound on the input norm. -/
def SmoothImageFactors (d r : ℕ) : Prop :=
  ∀ m : ℕ, ∃ R : ℕ, ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (X : ℝ → Rows H d), ContDiffOn ℝ ∞ X inputDomain →
      (∀ t ∈ inputDomain, rowRank (X t) ≤ r) →
      ∃ (C : ℝ → Mat d (width r)) (L : ℝ → Rows H (width r)),
        ImageFrame factorDomain X C L ∧
        (∀ t ∈ factorDomain, Factorization.FlatAt X t →
          Factorization.FlatAt C t ∧ Factorization.FlatAt L t) ∧
        ∀ B, JetBound hsNorm X (Icc (-7/4) (7/4)) R B →
          ∃ a b, JetBound frobenius C (Icc (-1) 1) m a ∧
            JetBound hsNorm L (Icc (-1) 1) m b ∧ a + b ≤ K * √B

/-- Exactly the qualitative consequence used by the finite relation proof. -/
def ImageFactors (d : ℕ) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (X : ℝ → Rows H d), ContDiffOn ℝ ∞ X inputDomain →
    ∃ (C : ℝ → Mat d (width d)) (L : ℝ → Rows H (width d)), ImageFrame factorDomain X C L

theorem SmoothImageFactors.qualitative (h : SmoothImageFactors d d) : ImageFactors d := by
  intro H _ _ _ X s
  obtain ⟨_, _, _, use⟩ := h 0
  obtain ⟨C, L, frame, _⟩ := use H X s (fun t _ ↦ rank_le (X t))
  exact ⟨C, L, frame⟩

theorem rank_zero (X : Rows H d) (h : rowRank X ≤ 0) (v : H) (i : Fin d) : X i v = 0 := by
  let f := (ContinuousLinearMap.pi X).toLinearMap
  have small : Subsingleton (LinearMap.range f) := finrank_zero_iff.mp (Nat.eq_zero_of_le_zero h)
  have e := small.elim (⟨f v, v, rfl⟩ : LinearMap.range f) 0
  exact congrArg (fun u : LinearMap.range f ↦ u.val i) e

private theorem zero_jet {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (x : ℝ) :
    Factorization.FlatAt (fun _ ↦ (0 : V)) x := by
  intro k
  simp

/-- The base case of the rank induction, with width and both norm bounds zero. -/
theorem smooth_image_rank_zero (d : ℕ) : SmoothImageFactors d 0 := by
  intro m
  refine ⟨0, 0, le_rfl, ?_⟩
  intro H _ _ _ X _ rank
  refine ⟨fun _ ↦ 0, fun _ ↦ 0,
    ⟨contDiffOn_const, contDiffOn_const, ?_, fun _ _ j ↦ j.elim0⟩,
    fun t _ _ ↦ ⟨zero_jet t, zero_jet t⟩, ?_⟩
  · intro t ht v i
    change -9/8 < t ∧ t < 9/8 at ht
    have mem : t ∈ inputDomain := by
      change -2 < t ∧ t < 2
      constructor <;> linarith
    rw [rank_zero _ (rank t mem)]
    simp
  · intro B _
    refine ⟨0, 0, ⟨le_rfl, ?_⟩, ⟨le_rfl, ?_⟩, by simp⟩
    · intro x _ k _
      rw [zero_jet x k]
      simp [frobenius]
    · intro x _ k _
      rw [zero_jet x k]
      simp [hsNorm]

end Submersion.Interval
