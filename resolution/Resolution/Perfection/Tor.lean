module

public import Resolution.Projective

/-!
# Vanishing of Tor by exactness after a change of rings

A resolution by finite free modules stays exact in some degree over an algebra `S` if and only if
the group `Tor` of `S` and the resolved module vanishes in this degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped Matrix

namespace Resolution

variable {R : Type} [CommRing R] {rank : ℕ → ℕ}

/-- Let the matrices `D 0, D 1, …` be an exact sequence of finite free modules, and let `ε` be a
surjection onto `M` whose kernel is the image of `D 0`. Then `Torᵢ₊₁(S, M) = 0` if and only if the
sequence stays exact over the algebra `S` between `D (i + 1)` and `D i`. -/
theorem isZero_tor_iff_of_presentation (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) R)
    (ex : ∀ i, Function.Exact (D (i + 1)).mulVec (D i).mulVec) {M : Type} [AddCommGroup M]
    [Module R M] {ε : (Fin (rank 0) → R) →ₗ[R] M} (surj : Function.Surjective ε)
    (hε : Function.Exact (D 0).mulVec ε) (S : Type) [CommRing S] [Algebra R S] {i : ℕ} :
    IsZero (((Tor (ModuleCat R) (i + 1)).obj (ModuleCat.of R S)).obj (ModuleCat.of R M)) ↔
      Function.Exact ((D (i + 1)).map (algebraMap R S)).mulVec
        ((D i).map (algebraMap R S)).mulVec := by
  let F := (MonoidalCategory.tensoringLeft (ModuleCat R)).obj (ModuleCat.of R S)
  have h := isExactResolution_mulVecLin D ex surj hε
  let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj h.complex
  have d_eq (j : ℕ) : K.d (j + 1) j = ModuleCat.ofHom ((D j).mulVecLin.lTensor S) := by
    change F.map (h.complex.d (j + 1) j) = _
    rw [h.complex_d]
    rfl
  have range := congrArg (fun f ↦ LinearMap.range f.hom) (d_eq (i + 1))
  have ker := congrArg (fun f ↦ LinearMap.ker f.hom) (d_eq i)
  refine (h.toProjectiveResolution.isoLeftDerivedObj F (i + 1)).isZero_iff.trans ?_
  refine (K.exactAt_iff_isZero_homology (i + 1)).symm.trans ?_
  rw [K.exactAt_iff' (i + 1 + 1) (i + 1) i (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff_range_eq_ker]
  refine Iff.trans ?_ (LinearMap.exact_iff.symm.trans (Function.Exact.iff_of_ladder_linearEquiv
    (mulVecLin_comp_piScalarRight (D (i + 1)) S) (mulVecLin_comp_piScalarRight (D i) S)).symm)
  exact ⟨fun h ↦ ker.symm.trans (h.symm.trans range), fun h ↦ range.trans (h.symm.trans ker.symm)⟩

/-- Let `M` be the image of the first matrix of an exact sequence of finite free modules over `R`.
If the sequence stays exact over the `R`-algebra `S` between `D (i + 2)` and `D (i + 1)`, then
`Torᵢ₊₁(S, M) = 0`. -/
theorem isZero_tor_of_exact (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) R)
    (ex : ∀ i, Function.Exact (D (i + 1)).mulVec (D i).mulVec) (S : Type) [CommRing S] [Algebra R S]
    {i : ℕ} (exS : Function.Exact ((D (i + 2)).map (algebraMap R S)).mulVec
      ((D (i + 1)).map (algebraMap R S)).mulVec) :
    IsZero (((Tor (ModuleCat R) (i + 1)).obj (ModuleCat.of R S)).obj
      (ModuleCat.of R (LinearMap.range (D 0).mulVecLin))) :=
  (isZero_tor_iff_of_presentation (rank := fun i ↦ rank (i + 1)) (fun i ↦ D (i + 1))
    (fun i ↦ ex (i + 1)) (D 0).mulVecLin.surjective_rangeRestrict (exact_rangeRestrict (ex 0))
    S).mpr exS

end Resolution
