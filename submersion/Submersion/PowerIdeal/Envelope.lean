module

public import Submersion.PowerIdeal.Closed

/-!
# From local syzygy bounds to an unbounded global family

At every center lift all components of a germ simultaneously, then make
the relation global by a cutoff supported inside its domain of validity.
A proposed finite list of global generators would give the same number
of generators at every center.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace Submersion.PowerIdeal

abbrev Stalk (n : ℕ) := SmoothGerm (𝓝 (center n))

def localRow (n : ℕ) (i : Fin 4) : Stalk n := germ _ (model n i)

/-- The local generator lower bound of the higher-dimensional paper. -/
def Lower (n : ℕ) : Prop :=
  ∃ b : Fin (order n) → Fin 4 → Stalk n,
    (∀ j, ∑ i, localRow n i * b j i = 0) ∧
    ∀ (q : ℕ) (c : Fin 4 → Fin q → Stalk n),
      (∀ l, ∑ i, localRow n i * c i l = 0) →
      (∀ j, ∃ h : Fin q → Stalk n, ∀ i, b j i = ∑ l, c i l * h l) → order n ≤ q

abbrev Label := (n : ℕ) × Fin (order n)

def Unbounded (u : Label → Fin 4 → Ring) : Prop :=
  (∀ j, ∑ i, row i * u j i = 0) ∧
  ∀ (q : ℕ) (c : Fin 4 → Fin q → Ring), (∀ l, ∑ i, row i * c i l = 0) →
    ¬ ∀ j, ∃ h : Fin q → Ring, ∀ i, u j i = ∑ l, c i l * h l

theorem globalize (n : ℕ) (v : Fin 4 → Stalk n) (h : ∑ i, localRow n i * v i = 0) :
    ∃ u : Fin 4 → Ring, (∑ i, row i * u i) = 0 ∧
      (∀ i, germ (𝓝 (center n)) (u i) = v i) ∧
      ∀ i, HasCompactSupport (u i).val := by
  let p := center n
  choose f hf using fun i ↦ germ_surjective (𝓝 p) (v i)
  have eq : germ (𝓝 p) (∑ i, row i * f i) = germ _ 0 := by
    simp only [map_sum, map_mul, hf, map_zero]
    simpa only [localRow, row_germ] using h
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (germ_eq.mp eq)
  let χ : ContDiffBump p := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  let b : Ring := ⟨χ, χ.contDiff⟩
  refine ⟨fun i ↦ b * f i, ?_, ?_, fun i ↦ χ.hasCompactSupport.mul_right⟩
  · simp_rw [mul_left_comm (row _) b, ← Finset.mul_sum]
    apply Subtype.ext
    funext x
    change χ x * (∑ i, row i * f i).val x = 0
    by_cases hx : dist x p < r
    · exact mul_eq_zero_of_right _ (sub hx)
    · exact mul_eq_zero_of_left (χ.zero_of_le_dist (le_of_not_gt hx)) _
  · intro i
    apply Eq.trans _ (hf i)
    apply germ_eq.mpr
    filter_upwards [χ.eventuallyEq_one] with x hx
    change χ x * (f i).val x = (f i).val x
    rw [hx, Pi.one_apply, one_mul]

theorem unbounded_of_lower (lower : ∀ n, Lower n) :
    ∃ u : Label → Fin 4 → Ring, Unbounded u ∧ ∀ j i, HasCompactSupport (u j i).val := by
  choose b syz need using lower
  choose u rel value comp using fun j : Label ↦ globalize j.1 (b j.1 j.2) (syz j.1 j.2)
  refine ⟨u, ⟨rel, ?_⟩, comp⟩
  intro q c hc all
  let ρ := germ (𝓝 (center q))
  have detect := need q q (fun i l ↦ ρ (c i l))
  have tooFew : order q ≤ q := by
    apply detect
    · intro l
      simpa only [ρ, localRow, row_germ, map_sum, map_mul, map_zero] using
        congrArg ρ (hc l)
    · intro j
      obtain ⟨h, eq⟩ := all ⟨q, j⟩
      refine ⟨fun l ↦ ρ (h l), fun i ↦ ?_⟩
      have e : ρ (u ⟨q,j⟩ i) = b q j i := value ⟨q,j⟩ i
      rw [← e, eq, map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ map_mul ρ _ _
  unfold order at tooFew
  omega

end Submersion.PowerIdeal
