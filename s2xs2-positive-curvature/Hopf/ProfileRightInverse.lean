import Hopf.TubeLemma

/-!
# Smooth right inverses on the locus of surjective linear maps

A fixed basis of the source identifies a covector with its coordinate raising.
The resulting Gram operator is invertible at every surjection.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Reduction

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

private def basisRaise : (X →L[ℝ] ℝ) →L[ℝ] X :=
  let b := Module.finBasis ℝ X
  ∑ i, (ContinuousLinearMap.apply ℝ ℝ (b i)).smulRight (b i)

private theorem basisRaise_separates (l : X →L[ℝ] ℝ) (h : l (basisRaise l) = 0) : l = 0 := by
  let b := Module.finBasis ℝ X
  have hs : ∑ i, (l (b i)) ^ 2 = 0 := by
    simpa [basisRaise, b, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
      map_sum, pow_two] using h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (l (b i))).mp hs
  have e : l.toLinearMap = 0 := b.ext fun i ↦ by
    simpa using hz i (Finset.mem_univ i)
  ext x
  exact LinearMap.congr_fun e x

private def liftTranspose (D : X →L[ℝ] Y) : (Y →L[ℝ] ℝ) →L[ℝ] X :=
  basisRaise.comp ((ContinuousLinearMap.compL ℝ X Y ℝ).flip D)

private def liftGram (D : X →L[ℝ] Y) : (Y →L[ℝ] ℝ) →L[ℝ] Y :=
  D.comp (liftTranspose D)

private theorem liftGram_invertible {D : X →L[ℝ] Y} (hd : Function.Surjective D) :
    (liftGram D).IsInvertible := by
  have hi : Function.Injective (liftGram D).toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro l hl
    have h : (l.comp D) (basisRaise (l.comp D)) = 0 := by
      change D (basisRaise (l.comp D)) = 0 at hl
      change l (D (basisRaise (l.comp D))) = 0
      rw [hl, map_zero]
    have he := basisRaise_separates (l.comp D) h
    ext y
    obtain ⟨x, rfl⟩ := hd y
    exact DFunLike.congr_fun he x
  have dim : Module.finrank ℝ (Y →L[ℝ] ℝ) = Module.finrank ℝ Y :=
    LinearMap.toContinuousLinearMap.symm.finrank_eq.trans Subspace.dual_finrank_eq
  let e := LinearEquiv.ofInjectiveOfFinrankEq (liftGram D).toLinearMap hi dim
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

/-- A right inverse varying smoothly over the surjective locus. -/
def rightLift (D : X →L[ℝ] Y) : Y →L[ℝ] X :=
  (liftTranspose D).comp (liftGram D).inverse

theorem rightLift_apply {D : X →L[ℝ] Y} (hd : Function.Surjective D) (y : Y) :
    D (rightLift D y) = y :=
  (liftGram_invertible hd).self_apply_inverse y

theorem rightLift_smooth {D : X →L[ℝ] Y} (hd : Function.Surjective D) :
    ContDiffAt ℝ ∞ (rightLift (X := X) (Y := Y)) D := by
  have ht : ContDiffAt ℝ ∞ (liftTranspose (X := X) (Y := Y)) D := by
    unfold liftTranspose
    apply ContDiffAt.clm_comp contDiffAt_const
    exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := X →L[ℝ] Y)
      (F := (Y →L[ℝ] ℝ) →L[ℝ] X →L[ℝ] ℝ) _).contDiffAt
  have hg : ContDiffAt ℝ ∞ (liftGram (X := X) (Y := Y)) D := contDiffAt_id.clm_comp ht
  exact ht.clm_comp ((liftGram_invertible hd).contDiffAt_map_inverse.comp D hg)

end Hopf.Ambient.Reduction
