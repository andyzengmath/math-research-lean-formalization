module

public import Submersion.Interval.Rational.Pivot
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Module

/-!
# Uniform complementary projections at a real root

The Euclidean orthogonal projection onto the range of Y has every entry
bounded by one, independently of the rank and of the size of Y.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local.Rational

variable {p d : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {Y : Rows H p} {W : Rows H d} {P : Mat p p} {Z : Mat d p}

abbrev Euclid (p : ℕ) := EuclideanSpace ℝ (Fin p)

def coord (p : ℕ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p ↦ ℝ)

def entries (T : Euclid p →L[ℝ] Euclid p) : Mat p p :=
  fun i j ↦ (T (EuclideanSpace.basisFun (Fin p) ℝ j)).ofLp i

theorem entries_norm (T : Euclid p →L[ℝ] Euclid p) {B : ℝ} (h : ‖T‖ ≤ B) :
    ‖entries T‖ ≤ B := by
  have b := (norm_nonneg T).trans h
  refine (pi_norm_le_iff_of_nonneg b).mpr fun i ↦
    (pi_norm_le_iff_of_nonneg b).mpr fun j ↦ ?_
  refine (PiLp.norm_apply_le _ i).trans ((T.le_opNorm _).trans ?_)
  rw [(EuclideanSpace.basisFun (Fin p) ℝ).orthonormal.norm_eq_one j, mul_one]
  exact h

theorem entries_apply (T : Euclid p →L[ℝ] Euclid p) (v : Fin p → ℝ) :
    mix (entries T) v = (T (WithLp.toLp 2 v)).ofLp := by
  let b := EuclideanSpace.basisFun (Fin p) ℝ
  funext i
  let f : Euclid p →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp ((coord p).toContinuousLinearMap.comp T)
  have h := congrArg f (b.sum_repr (WithLp.toLp 2 v))
  simp only [map_sum, map_smul, b, EuclideanSpace.basisFun_repr] at h
  rw [← show ∑ j, v j • f (b j) = (T (WithLp.toLp 2 v)).ofLp i from h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact mul_comm _ _

structure Projection (Y : Rows H p) (P : Mat p p) : Prop where
  bound : ‖P‖ ≤ 1
  image : ∀ v : Fin p → ℝ, ∃ w, mix P v = atVector Y w
  fixes : ∀ w, mix P (atVector Y w) = atVector Y w

theorem choose_projection (Y : Rows H p) : ∃ P, Projection Y P := by
  let M := (coord p).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi Y)
  let S := LinearMap.range M.toLinearMap
  have e (w) : WithLp.toLp 2 (atVector Y w) = M w := rfl
  refine ⟨entries S.starProjection, entries_norm _ S.starProjection_norm_le, ?_, ?_⟩
  · intro v
    rw [entries_apply, S.starProjection_apply]
    obtain ⟨w, hw⟩ := (S.orthogonalProjectionOnto (WithLp.toLp 2 v)).property
    refine ⟨w, ?_⟩
    exact congrArg WithLp.ofLp hw.symm
  · intro w
    rw [entries_apply, Submodule.starProjection_eq_self_iff.mpr
      (show WithLp.toLp 2 (atVector Y w) ∈ S from ⟨w, (e w).symm⟩)]

theorem Projection.idem (h : Projection Y P) : mix P P = P := by
  apply matrix_ext
  intro v
  obtain ⟨w, e⟩ := h.image v
  rw [mix_assoc, e, h.fixes]

theorem Projection.reproduces (h : Projection Y P) : mix P Y = Y := by
  funext i
  apply ContinuousLinearMap.ext
  intro w
  have e := h.fixes w
  rw [← at_mix] at e
  exact congrFun e i

theorem Projection.annihilates (h : Projection Y P) (com : Compatible 0 Z Y W) :
    mix Z P = 0 := by
  apply matrix_ext
  intro v
  obtain ⟨w, e⟩ := h.image v
  rw [mix_assoc, e, ← at_mix, ← equation com, zero_smul, zero_mix]
  rfl

def first (P : Mat p p) (q : ℝ) := P + q • (eye p - P)
def second (P : Mat p p) (q : ℝ) := eye p - P + q • P

theorem Projection.pivot (h : Projection Y P) (q : ℝ) : Pivot q Y (first P q) (second P q) := by
  constructor
  · simp only [first, second, add_mix, smul_mix, sub_mix, eye_mix, mix_add, mix_smul, mix_sub,
      mix_eye, h.idem]
    module
  · simp only [first, second, add_mix, smul_mix, sub_mix, eye_mix, mix_add, mix_smul, mix_sub,
      mix_eye, h.idem]
    module
  · rintro rfl
    simpa [first, second, add_sub_cancel] using h.image

end Submersion.Interval.Local.Rational
