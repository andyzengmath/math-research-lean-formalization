module

public import HomDescent.Projective
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# Finite blocks of a completed projective tensor

Projecting the two factors gives the individual tensor blocks. Their
single-coordinate inclusions sum to the inverse, including when either
index type is empty.
-/

@[expose] public section

noncomputable section
namespace HomDescent.Projective

universe ui uj ue uc ux uf ud

section Factors

variable {E : Type ue} {C : Type uc} {F : Type uf} {D : Type ud}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup C] [NormedSpace ℂ C]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup D] [NormedSpace ℂ D]
  (P : Projective.{ue,uc,ux} E C) (Q : Projective.{uf,ud,ux} F D)
  (f : E →L[ℂ] F) (g : C →L[ℂ] D)

/-- Apply bounded maps to both tensor factors. -/
def mapFactors : P.X →L[ℂ] Q.X :=
  P.lift ((Q.tmul.comp f).flip.comp g).flip

theorem mapFactors_tmul (x : E) (y : C) :
    P.mapFactors Q f g (P.tmul x y) = Q.tmul (f x) (g y) :=
  P.lift_tmul ((Q.tmul.comp f).flip.comp g).flip x y

end Factors

variable {I : Type ui} {J : Type uj} [Fintype I] [Fintype J]
  {E : I → Type ue} {C : J → Type uc}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
  [∀ j, NormedAddCommGroup (C j)] [∀ j, NormedSpace ℂ (C j)]
  (U : Projective.{max ui ue,max uj uc,ux} (∀ i, E i) (∀ j, C j))
  (P : ∀ i j, Projective.{ue,uc,ux} (E i) (C j))

/-- Project to the pair of coordinates `(i,j)`. -/
def blockProj (i : I) (j : J) : U.X →L[ℂ] (P i j).X :=
  U.mapFactors (P i j) (.proj i) (.proj j)

theorem blockProj_tmul (i : I) (j : J) (x : ∀ i, E i) (y : ∀ j, C j) :
    U.blockProj P i j (U.tmul x y) = (P i j).tmul (x i) (y j) :=
  U.mapFactors_tmul (P i j) (.proj i) (.proj j) x y

def toBlocks : U.X →L[ℂ] (∀ i j, (P i j).X) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ U.blockProj P i j

variable [DecidableEq I] [DecidableEq J]

/-- Include a single tensor block into the total space. -/
def blockIncl (i : I) (j : J) : (P i j).X →L[ℂ] U.X :=
  (P i j).mapFactors U (.single ℂ E i) (.single ℂ C j)

theorem blockIncl_tmul (i : I) (j : J) (x : E i) (y : C j) :
    U.blockIncl P i j ((P i j).tmul x y) = U.tmul (Pi.single i x) (Pi.single j y) :=
  (P i j).mapFactors_tmul U (.single ℂ E i) (.single ℂ C j) x y

theorem blockProj_blockIncl (i : I) (j : J) (z : (P i j).X) :
    U.blockProj P i j (U.blockIncl P i j z) = z := by
  have eq : (U.blockProj P i j).comp (U.blockIncl P i j) = ContinuousLinearMap.id ℂ _ := by
    apply (P i j).hom_ext
    intro x y
    rw [ContinuousLinearMap.comp_apply, blockIncl_tmul, blockProj_tmul, Pi.single_eq_same,
      Pi.single_eq_same, ContinuousLinearMap.id_apply]
  exact DFunLike.congr_fun eq z

theorem blockProj_blockIncl_of_ne (i : I) (j : J) (k : I) (l : J)
    (h : i ≠ k ∨ j ≠ l) (z : (P k l).X) :
    U.blockProj P i j (U.blockIncl P k l z) = 0 := by
  have eq : (U.blockProj P i j).comp (U.blockIncl P k l) = 0 := by
    apply (P k l).hom_ext
    intro x y
    rw [ContinuousLinearMap.comp_apply, blockIncl_tmul, blockProj_tmul, zero_apply]
    rcases h with hi | hj
    · rw [Pi.single_eq_of_ne hi, map_zero, zero_apply]
    · rw [Pi.single_eq_of_ne hj, map_zero]
  exact DFunLike.congr_fun eq z

def combineBlocks : (∀ i j, (P i j).X) →L[ℂ] U.X :=
  ∑ i, ∑ j, (U.blockIncl P i j).comp
    ((ContinuousLinearMap.proj j : (∀ t, (P i t).X) →L[ℂ] (P i j).X).comp
      (ContinuousLinearMap.proj i))

theorem combineBlocks_apply (z : ∀ i j, (P i j).X) :
    U.combineBlocks P z = ∑ i, ∑ j, U.blockIncl P i j (z i j) := by
  simp only [combineBlocks, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]

theorem toBlocks_combineBlocks :
    (U.toBlocks P).comp (U.combineBlocks P) = ContinuousLinearMap.id ℂ _ := by
  apply ContinuousLinearMap.ext
  intro z
  funext i j
  change U.blockProj P i j (U.combineBlocks P z) = z i j
  rw [combineBlocks_apply, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ _), blockProj_blockIncl]
    intro l _ hl
    exact U.blockProj_blockIncl_of_ne P i j i l (Or.inr hl.symm) _
  · intro k _ hk
    rw [map_sum]
    exact Finset.sum_eq_zero fun l _ ↦ U.blockProj_blockIncl_of_ne P i j k l (Or.inl hk.symm) _

theorem combineBlocks_toBlocks :
    (U.combineBlocks P).comp (U.toBlocks P) = ContinuousLinearMap.id ℂ _ := by
  apply U.hom_ext
  intro x y
  rw [ContinuousLinearMap.comp_apply, combineBlocks_apply, ContinuousLinearMap.id_apply]
  change ∑ i, ∑ j, U.blockIncl P i j (U.blockProj P i j (U.tmul x y)) = U.tmul x y
  simp only [blockProj_tmul, blockIncl_tmul]
  simp_rw [← map_sum, Finset.univ_sum_single]
  change ∑ i, U.tmul.flip y (Pi.single i (x i)) = U.tmul.flip y x
  rw [← map_sum, Finset.univ_sum_single]

/-- Finite product decomposition of the completed projective tensor. -/
def blocks : U.X ≃L[ℂ] (∀ i j, (P i j).X) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (U.toBlocks P) (U.combineBlocks P)
    (U.toBlocks_combineBlocks P) (U.combineBlocks_toBlocks P)

theorem blocks_apply (z : U.X) (i : I) (j : J) :
    U.blocks P z i j = U.blockProj P i j z := rfl

theorem blocks_tmul (x : ∀ i, E i) (y : ∀ j, C j) (i : I) (j : J) :
    U.blocks P (U.tmul x y) i j = (P i j).tmul (x i) (y j) :=
  U.blockProj_tmul P i j x y

theorem blocks_symm_apply (z : ∀ i j, (P i j).X) :
    (U.blocks P).symm z = ∑ i, ∑ j, U.blockIncl P i j (z i j) :=
  U.combineBlocks_apply P z

theorem blocks_symm_tmul (x : ∀ i, E i) (y : ∀ j, C j) :
    (U.blocks P).symm (fun i j ↦ (P i j).tmul (x i) (y j)) = U.tmul x y := by
  have eq : U.blocks P (U.tmul x y) = fun i j ↦ (P i j).tmul (x i) (y j) :=
    funext fun i ↦ funext (U.blocks_tmul P x y i)
  rw [← eq, (U.blocks P).symm_apply_apply]

end HomDescent.Projective
