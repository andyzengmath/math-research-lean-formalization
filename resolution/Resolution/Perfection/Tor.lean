module

public import Resolution.Algebra.FreeResolution

/-!
# Vanishing of Tor by exactness after a change of rings

If a resolution by finite free modules stays exact in some degree over an algebra `S`, then the
group `Tor` of `S` and the resolved module vanishes in this degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped Matrix

namespace Resolution

variable {R : Type} [CommRing R] {rank : ℕ → ℕ}

/-- If two matrices over `R` give an exact sequence over the algebra `S`, then the tensor products
with `S` of their linear maps form an exact sequence. -/
theorem exact_lTensor {a b e : ℕ} {A : Matrix (Fin a) (Fin b) R}
    {B : Matrix (Fin b) (Fin e) R} {S : Type} [CommRing S] [Algebra R S]
    (exS : Function.Exact (B.map (algebraMap R S)).mulVec (A.map (algebraMap R S)).mulVec) :
    Function.Exact (B.mulVecLin.lTensor S) (A.mulVecLin.lTensor S) :=
  (Function.Exact.iff_of_ladder_linearEquiv (mulVecLin_comp_piScalarRight B S)
    (mulVecLin_comp_piScalarRight A S)).mp exS

/-- Let the matrices `D 0, D 1, …` be an exact sequence of finite free modules, and let `ε` be a
surjection onto `M` whose kernel is the image of `D 0`. If the sequence stays exact over the
algebra `S` between `D (i + 1)` and `D i`, then `Torᵢ₊₁(S, M) = 0`. -/
theorem isZero_tor_of_presentation (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) R)
    (ex : ∀ i, Function.Exact (D (i + 1)).mulVec (D i).mulVec) {M : Type} [AddCommGroup M]
    [Module R M] {ε : (Fin (rank 0) → R) →ₗ[R] M} (surj : Function.Surjective ε)
    (hε : Function.Exact (D 0).mulVec ε) (S : Type) [CommRing S] [Algebra R S] {i : ℕ}
    (exS : Function.Exact ((D (i + 1)).map (algebraMap R S)).mulVec
      ((D i).map (algebraMap R S)).mulVec) :
    IsZero (((Tor (ModuleCat R) (i + 1)).obj (ModuleCat.of R S)).obj (ModuleCat.of R M)) := by
  let F := (MonoidalCategory.tensoringLeft (ModuleCat R)).obj (ModuleCat.of R S)
  let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (freeComplex D ex)
  have d_eq (j : ℕ) : K.d (j + 1) j = ModuleCat.ofHom ((D j).mulVecLin.lTensor S) := by
    change F.map ((freeComplex D ex).d (j + 1) j) = _
    rw [freeComplex_d]
    rfl
  refine IsZero.of_iso ?_ ((freeResolution D ex surj hε).isoLeftDerivedObj F (i + 1))
  refine (K.exactAt_iff_isZero_homology (i + 1)).mp ?_
  rw [K.exactAt_iff' (i + 1 + 1) (i + 1) i (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  intro v hv
  obtain ⟨w, hw⟩ := (exact_lTensor exS v).mp
    ((congrArg (fun f ↦ f.hom v) (d_eq i)).symm.trans hv)
  exact ⟨w, (congrArg (fun f ↦ f.hom w) (d_eq (i + 1))).trans hw⟩

/-- Let `M` be the image of the first matrix of an exact sequence of finite free modules over `R`.
If the sequence stays exact over the `R`-algebra `S` between `D (i + 2)` and `D (i + 1)`, then
`Torᵢ₊₁(S, M) = 0`. -/
theorem isZero_tor_of_exact (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) R)
    (ex : ∀ i, Function.Exact (D (i + 1)).mulVec (D i).mulVec) (S : Type) [CommRing S] [Algebra R S]
    {i : ℕ} (exS : Function.Exact ((D (i + 2)).map (algebraMap R S)).mulVec
      ((D (i + 1)).map (algebraMap R S)).mulVec) :
    IsZero (((Tor (ModuleCat R) (i + 1)).obj (ModuleCat.of R S)).obj
      (ModuleCat.of R (LinearMap.range (D 0).mulVecLin))) :=
  isZero_tor_of_presentation (rank := fun i ↦ rank (i + 1)) (fun i ↦ D (i + 1))
    (fun i ↦ ex (i + 1)) (D 0).mulVecLin.surjective_rangeRestrict (exact_rangeRestrict (ex 0)) S exS

end Resolution
