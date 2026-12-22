module

public import Submersion.Factorization.GramJets.Remainder
public import Submersion.Interval.Rational.Projection

/-!
# Finite-dimensional operator coordinates for positive jets

The input norm is the operator norm on Euclidean space. Entries are
continuous linear tests, so symmetry of the values passes to all jets.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.GramJets

open Submersion.Interval Interval.Local Interval.Local.Rational
open scoped InnerProductSpace

abbrev Op (p : ℕ) := Euclid p →L[ℝ] Euclid p

def coordinates (p : ℕ) : Op p →L[ℝ] Mat p p :=
  LinearMap.toContinuousLinearMap
    { toFun := entries
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

variable {p : ℕ} {G : ℝ → Op p} {T S : Op p} {x D : ℝ}

theorem entry_le (T : Op p) (i j) : |entries T i j| ≤ ‖T‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans (entries_norm T le_rfl))

theorem eval_form (T : Op p) (v : Fin p → ℝ) :
    star v ⬝ᵥ (Matrix.of (entries T)).mulVec v =
      ⟪T (WithLp.toLp 2 v), WithLp.toLp 2 v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial, ← entries_apply]
  rfl

theorem positive_form (h : PSD (entries T)) (v : Euclid p) :
    0 ≤ ⟪T v, v⟫_ℝ := by
  have e := h.dotProduct_mulVec_nonneg v.ofLp
  rwa [eval_form, WithLp.toLp_ofLp] at e

theorem positive_shift (h : PSD (entries T)) (b : ‖T-S‖ ≤ D) (v : Euclid p) :
    0 ≤ ⟪(S + D • ContinuousLinearMap.id ℝ (Euclid p)) v, v⟫_ℝ := by
  have l := (real_inner_le_norm ((T-S) v) v).trans
    (mul_le_mul_of_nonneg_right (((T-S).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right b (norm_nonneg v))) (norm_nonneg v))
  change ⟪T v - S v, v⟫_ℝ ≤ _ at l
  rw [inner_sub_left] at l
  change 0 ≤ ⟪S v + D • v, v⟫_ℝ
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith only [l, positive_form h v]

theorem op_jet_symmetric (s : ContDiffAt ℝ ∞ G x) (h : ∀ᶠ t in 𝓝 x, PSD (entries (G t)))
    (n : ℕ) (i j : Fin p) :
    entries (iteratedDeriv n G x) j i = entries (iteratedDeriv n G x) i j := by
  let L := fun i j ↦ (ContinuousLinearMap.proj (R := ℝ) j).comp
    ((ContinuousLinearMap.proj (R := ℝ) i).comp (coordinates p))
  have e : L j i ∘ G =ᶠ[𝓝 x] L i j ∘ G := h.mono fun t ht ↦ symmetric ht i j
  have u := e.iteratedDeriv_eq n
  rw [linear_jet _ s, linear_jet _ s] at u
  exact u

theorem entries_jetSum (G : ℝ → Op p) (x r : ℝ) (d : ℕ) (t : ℝ) (i j : Fin p) :
    entries (jetSum G x r d t) i j =
      ∑ l ∈ Finset.range d, ((l.factorial : ℝ)⁻¹ * (r*t)^l) *
        entries (iteratedDeriv l G x) i j := by
  change coordinates p (jetSum G x r d t) i j = _
  simp only [jetSum, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

theorem identity_symm (i j : Fin p) :
    entries (ContinuousLinearMap.id ℝ (Euclid p)) i j =
      entries (ContinuousLinearMap.id ℝ (Euclid p)) j i := by
  simp [entries, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]

theorem jetSum_psd (s : ContDiffAt ℝ ∞ G x) (h : ∀ᶠ t in 𝓝 x, PSD (entries (G t)))
    (r : ℝ) (d : ℕ) (t : ℝ) (b : PSD (entries T)) (le : ‖T - jetSum G x r d t‖ ≤ D) :
    PSD (entries (jetSum G x r d t + D • ContinuousLinearMap.id ℝ (Euclid p))) := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    change entries (jetSum G x r d t) j i +
      D * entries (ContinuousLinearMap.id ℝ (Euclid p)) j i =
      entries (jetSum G x r d t) i j + D * entries (ContinuousLinearMap.id ℝ (Euclid p)) i j
    rw [identity_symm j i, entries_jetSum, entries_jetSum]
    simp only [op_jet_symmetric s h _ i j]
  intro v
  rw [eval_form]
  exact positive_shift b le _

end Submersion.Factorization.GramJets
