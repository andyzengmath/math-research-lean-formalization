module

public import Submersion.Interval.Assembly.Finite

/-!
# Jets of the two assembled factors

Stacking is contractive for the maximum product norm. The conversion to
the two norms in the paper costs only the fixed output sizes.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace Submersion.Interval.Assembly

open Factorization

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem map_jet (L : V →L[ℝ] W) {f : ℝ → V} (s : ContDiff ℝ ∞ f) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (L ∘ f) x = L (iteratedDeriv k f x) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left s.contDiffAt (by simp),
    iteratedDeriv_eq_iteratedFDeriv]
  rfl

theorem pair_jet {f : ℝ → V} {g : ℝ → W} (s : ContDiff ℝ ∞ f) (t : ContDiff ℝ ∞ g)
    (k : ℕ) (x : ℝ) : iteratedDeriv k (fun y ↦ (f y, g y)) x =
      (iteratedDeriv k f x, iteratedDeriv k g x) :=
  Prod.ext (map_jet (ContinuousLinearMap.fst ℝ V W) (s.prodMk t) k x).symm
    (map_jet (ContinuousLinearMap.snd ℝ V W) (s.prodMk t) k x).symm

variable {d n m : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {S : Set ℝ} {Z : ℝ → Pair H d n}

theorem frobenius_bound {C : Mat d n} {B : ℝ} (p : 0 ≤ B) (h : ‖C‖ ≤ B) :
    frobenius C ≤ √((d : ℝ)*n) * B := by
  have e (i j) : (C i j)^2 ≤ B^2 := by
    rw [sq_le_sq, abs_of_nonneg p, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans h)
  have le : (∑ i, ∑ j, C i j ^ 2) ≤ ∑ _ : Fin d, ∑ _ : Fin n, B^2 :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ e i j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc] at le
  exact (Real.sqrt_le_sqrt le).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq p])

theorem hs_bound {X : Rows H n} {B : ℝ} (p : 0 ≤ B) (h : ‖X‖ ≤ B) :
    hsNorm X ≤ √(n : ℝ) * B := by
  have le : (∑ j, ‖X j‖ ^ 2) ≤ ∑ _ : Fin n, B^2 :=
    Finset.sum_le_sum fun j _ ↦ (sq_le_sq₀ (norm_nonneg _) p).mpr
      ((norm_le_pi_norm X j).trans h)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at le
  exact (Real.sqrt_le_sqrt le).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq p])

def conversion (d n : ℕ) := √((d:ℝ)*n) + √(n:ℝ)

theorem split_bounds (s : ContDiff ℝ ∞ Z) {B : ℝ} (bound : JetBound norm Z S m B) :
    ∃ a b, JetBound frobenius (fun t ↦ (Z t).1) S m a ∧
      JetBound hsNorm (fun t ↦ (Z t).2) S m b ∧ a + b ≤ conversion d n * B := by
  have p := bound.1
  refine ⟨√((d:ℝ)*n) * B, √(n:ℝ) * B, ⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩,
    by rw [conversion, add_mul]⟩
  · intro x hx j hj
    have e := bound.2 x hx j hj
    rw [Prod.norm_def, max_le_iff] at e
    change frobenius (iteratedDeriv j (ContinuousLinearMap.fst ℝ _ _ ∘ Z) x) ≤ _
    rw [map_jet _ s]
    exact frobenius_bound p e.1
  · intro x hx j hj
    have e := bound.2 x hx j hj
    rw [Prod.norm_def, max_le_iff] at e
    change hsNorm (iteratedDeriv j (ContinuousLinearMap.snd ℝ _ _ ∘ Z) x) ≤ _
    rw [map_jet _ s]
    exact hs_bound p e.2

theorem split_flat (s : ContDiff ℝ ∞ Z) {x : ℝ} (h : FlatAt Z x) :
    FlatAt (fun t ↦ (Z t).1) x ∧ FlatAt (fun t ↦ (Z t).2) x := by
  constructor
  · intro k
    change iteratedDeriv k (ContinuousLinearMap.fst ℝ _ _ ∘ Z) x = 0
    rw [map_jet _ s, h k, map_zero]
  · intro k
    change iteratedDeriv k (ContinuousLinearMap.snd ℝ _ _ ∘ Z) x = 0
    rw [map_jet _ s, h k, map_zero]

def join (U : ℕ → ℝ → Pair H d n) (x : ℝ) := stack (U 0 x, U 1 x)

variable {U : ℕ → ℝ → Pair H d n}

theorem join_smooth (s : ∀ p, ContDiff ℝ ∞ (U p)) : ContDiff ℝ ∞ (join U) :=
  stackL.contDiff.comp ((s 0).prodMk (s 1))

theorem join_jet (s : ∀ p, ContDiff ℝ ∞ (U p)) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (join U) x =
      stack (iteratedDeriv j (U 0) x, iteratedDeriv j (U 1) x) := by
  change iteratedDeriv j (stackL ∘ fun t ↦ (U 0 t, U 1 t)) x = _
  rw [map_jet _ ((s 0).prodMk (s 1)), pair_jet (s 0) (s 1)]
  rfl

theorem join_flat (s : ∀ p, ContDiff ℝ ∞ (U p)) {x : ℝ} (h : ∀ p, FlatAt (U p) x) :
    FlatAt (join U) x := by
  intro j
  rw [join_jet s, h 0 j, h 1 j]
  exact map_zero stackL

theorem join_bound (s : ∀ p, ContDiff ℝ ∞ (U p)) {B : ℝ} (p : 0 ≤ B)
    (b : ∀ i x j, j ≤ m → ‖iteratedDeriv j (U i) x‖ ≤ B) :
    JetBound norm (join U) (Icc (-1) 1) m B := by
  refine ⟨p, fun x _ j hj ↦ ?_⟩
  rw [join_jet s]
  refine (stack_norm _).trans ?_
  rw [Prod.norm_def]
  exact max_le (b _ _ _ hj) (b _ _ _ hj)

end Submersion.Interval.Assembly
