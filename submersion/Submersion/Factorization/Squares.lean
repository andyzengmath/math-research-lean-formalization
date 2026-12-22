module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Flatness of individual real square summands

Flatness here means vanishing of every derivative at a point. For any finite
sum of real squares this property passes to each summand, independently of
the analytic construction of the factors.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace Submersion.Factorization

/-- A zero of infinite order. The order zero condition includes the function value. -/
def FlatAt {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ → V) (x : ℝ) : Prop :=
  ∀ k : ℕ, iteratedDeriv k f x = 0

/-- One family of smooth factors on the specified domain, flat at all flat zeros. -/
def SquaresOn (I : Set ℝ) (f : ℝ → ℝ) (n : ℕ) : Prop :=
  ∃ u : Fin n → ℝ → ℝ, (∀ i, ContDiffOn ℝ ∞ (u i) I) ∧
    (∀ x ∈ I, f x = ∑ i, (u i x) ^ 2) ∧ ∀ x ∈ I, FlatAt f x → ∀ i, FlatAt (u i) x

/-- The scalar target in Theorem I. -/
def FourSquares : Prop :=
  ∀ (I : Set ℝ), I.Nonempty → IsOpen I → OrdConnected I → ∀ (f : ℝ → ℝ),
    ContDiffOn ℝ ∞ f I → (∀ x ∈ I, 0 ≤ f x) → SquaresOn I f 4

private theorem central_term {g : ℝ → ℝ} {x : ℝ} {k : ℕ}
    (hg : ContDiffAt ℝ (↑(k + k)) g x) (vanish : ∀ j < k, iteratedDeriv j g x = 0) :
    iteratedDeriv (k + k) (fun t ↦ g t ^ 2) x =
      ((k + k).choose k : ℝ) * (iteratedDeriv k g x) ^ 2 := by
  simp only [sq]
  rw [iteratedDeriv_fun_mul hg hg,
    Finset.sum_eq_single_of_mem k (by simp)]
  · rw [Nat.add_sub_cancel, mul_assoc]
  · intro j hj hne
    have hj' := Finset.mem_range_succ_iff.mp hj
    rcases lt_or_gt_of_ne hne with lt | gt
    · rw [vanish j lt, mul_zero, zero_mul]
    · rw [vanish _ (by omega : k + k - j < k), mul_zero]

theorem jets_of_sum_sq {ι : Type} [Fintype ι] {u : ι → ℝ → ℝ} {f : ℝ → ℝ} {x : ℝ}
    {m : ℕ} (hu : ∀ i, ContDiffAt ℝ (↑(m + m)) (u i) x)
    (eq : f =ᶠ[𝓝 x] (fun t ↦ ∑ i, u i t ^ 2)) (hf : FlatAt f x)
    (i : ι) (k : ℕ) (hk : k ≤ m) : iteratedDeriv k (u i) x = 0 := by
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    have h (j) := (hu j).of_le (show (↑(k + k) : WithTop ℕ∞) ≤ ↑(m + m) by
      exact_mod_cast Nat.add_le_add hk hk)
    have e := (eq.iteratedDeriv_eq (k + k)).symm.trans (hf _)
    rw [iteratedDeriv_fun_sum (f := fun i t ↦ u i t ^ 2) (fun j _ ↦ (h j).pow 2)] at e
    simp_rw [fun j ↦ central_term (k := k) (h j) (fun l hl ↦ ih l hl j (by omega))] at e
    have pos : 0 < ((k + k).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
      mul_nonneg pos.le (sq_nonneg (iteratedDeriv k (u j) x)))).mp e i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left pos.ne')

theorem flatAt_of_sum_sq {ι : Type} [Fintype ι] {u : ι → ℝ → ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hu : ∀ i, ContDiffAt ℝ ∞ (u i) x)
    (eq : f =ᶠ[𝓝 x] (fun t ↦ ∑ i, u i t ^ 2)) (hf : FlatAt f x) (i : ι) :
    FlatAt (u i) x :=
  fun k ↦ jets_of_sum_sq (m := k) (fun j ↦ (hu j).of_le (by simp)) eq hf i k le_rfl

/-- Once the identity is established, the flat-zero clause follows for the same family. -/
theorem squares_of_identity {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ} {n : ℕ}
    (u : Fin n → ℝ → ℝ) (hu : ∀ i, ContDiffOn ℝ ∞ (u i) I)
    (eq : ∀ x ∈ I, f x = ∑ i, u i x ^ 2) : SquaresOn I f n := by
  refine ⟨u, hu, eq, fun x hx hf i ↦ ?_⟩
  exact flatAt_of_sum_sq (fun j ↦ (hu j).contDiffAt (hI.mem_nhds hx))
    ((hI.eventually_mem hx).mono eq) hf i

theorem four_of_root {I : Set ℝ} (hI : IsOpen I) {f u : ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ u I) (eq : ∀ x ∈ I, f x = u x ^ 2) : SquaresOn I f 4 := by
  classical
  apply squares_of_identity hI (fun i ↦ if i = 0 then u else fun _ ↦ 0)
  · intro i
    split
    · exact hu
    · exact contDiffOn_const
  · intro x hx
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · simpa using eq x hx
    · intro i _ hi
      simp [hi]

theorem four_of_positive {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f I) (hp : ∀ x ∈ I, 0 < f x) : SquaresOn I f 4 :=
  four_of_root hI (hf.sqrt fun x hx ↦ (hp x hx).ne')
    (fun x hx ↦ (Real.sq_sqrt (hp x hx).le).symm)

/-- Undo a positive smooth damping and a smooth change of parameter. -/
theorem undamp {I : Set ℝ} (hI : IsOpen I) {f g p w : ℝ → ℝ} {n : ℕ}
    (hp : ContDiffOn ℝ ∞ p I) (hw : ContDiffOn ℝ ∞ w I)
    (hn : ∀ x ∈ I, w x ≠ 0) (eq : ∀ x ∈ I, g (p x) = w x ^ 2 * f x)
    (hg : SquaresOn univ g n) : SquaresOn I f n := by
  obtain ⟨u, hu, he, _⟩ := hg
  apply squares_of_identity hI (fun i x ↦ u i (p x) / w x)
  · exact fun i ↦ (((contDiffOn_univ.mp (hu i)).comp_contDiffOn hp).div hw hn)
  · intro x hx
    simp_rw [div_pow, div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv]
    rw [← he _ (mem_univ _), eq x hx, mul_div_cancel_left₀ _ (pow_ne_zero _ (hn x hx))]

end Submersion.Factorization
