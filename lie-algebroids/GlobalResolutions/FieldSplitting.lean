module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Splittings of complexes over a field

Splitting the differentials onto cycles contracts any acyclic complex of
vector spaces. Extending this contraction to the middle term of a short
exact sequence gives a chain retraction. Both constructions work in all
integer degrees at once.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u

namespace GlobalResolutions.Relative

variable {k : Type u} [Field k] {X Y : ChainComplex (ModuleCat.{u} k) ℤ}

/-- Lift the cycles in degree `i` to degree `i + 1` and project onto the cycles
along these lifts. The projection followed by the lift contracts the complex. -/
private theorem contract (hX : X.Acyclic) : Nonempty (Homotopy (𝟙 X) 0) := by
  have lifts (i j : ℤ) (hji : (ComplexShape.down ℤ).Rel j i) :
      ∃ s : X.cycles i ⟶ X.X j, s ≫ X.d j i = X.iCycles i := by
    have hex := (X.exactAt_iff' j i _ ((ComplexShape.down ℤ).prev_eq' hji) rfl).mp (hX i)
    exact ⟨hex.liftFromProjective (X.iCycles i) (X.iCycles_d i _),
      hex.liftFromProjective_comp (X.iCycles i) (X.iCycles_d i _)⟩
  choose s hs using lifts
  have down (i : ℤ) : (ComplexShape.down ℤ).Rel i (i - 1) :=
    ComplexShape.down_mk _ _ (sub_add_cancel i 1)
  have projections (i : ℤ) : ∃ r : X.X i ⟶ X.cycles i,
      r ≫ X.iCycles i = 𝟙 _ - X.toCycles i (i - 1) ≫ s (i - 1) i (down i) := by
    let e := 𝟙 (X.X i) - X.toCycles i (i - 1) ≫ s (i - 1) i (down i)
    have he : e ≫ X.d i (i - 1) = 0 := by
      dsimp only [e]
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc,
        hs, toCycles_i, sub_self]
    exact ⟨X.liftCycles' e _ (down i) he, X.liftCycles_i e _ _ he⟩
  choose r hr using projections
  have dr (i j : ℤ) : X.d i j ≫ r j = X.toCycles i j := by
    rw [← cancel_mono (X.iCycles j), Category.assoc, hr, Preadditive.comp_sub,
      Category.comp_id, ← Category.assoc, d_toCycles, zero_comp, sub_zero, toCycles_i]
  let h (i j : ℤ) (hji : (ComplexShape.down ℤ).Rel j i) := r i ≫ s i j hji
  have eq : Homotopy.nullHomotopicMap' h = 𝟙 X := by
    apply HomologicalComplex.hom_ext
    intro i
    rw [Homotopy.nullHomotopicMap'_f (ComplexShape.down_mk (i + 1) i rfl) (down i), id_f]
    dsimp only [h]
    rw [← Category.assoc, dr, Category.assoc, hs, hr, add_comm, sub_add_cancel]
  exact ⟨(Homotopy.ofEq eq.symm).trans (Homotopy.nullHomotopy' h)⟩

/-- Extend the homotopy along the inclusion using a degreewise retraction.
Its boundary is a chain map restricting to the identity on the subcomplex. -/
private theorem split {S : ShortComplex (ChainComplex (ModuleCat.{u} k) ℤ)}
    (hS : S.ShortExact) (h : Homotopy (𝟙 S.X₁) 0) : Nonempty S.Splitting := by
  let degreewise (i : ℤ) := (hS.map_of_exact (eval (ModuleCat.{u} k) _ i)).splittingOfProjective
  let r (i : ℤ) : S.X₂.X i ⟶ S.X₁.X i := (degreewise i).r
  have hr (i : ℤ) : S.f.f i ≫ r i = 𝟙 _ := (degreewise i).f_r
  let R : S.X₂ ⟶ S.X₁ := Homotopy.nullHomotopicMap fun i j => r i ≫ h.hom i j
  have hR : S.f ≫ R = 𝟙 _ := by
    dsimp only [R]
    rw [Homotopy.comp_nullHomotopicMap]
    simp only [← Category.assoc, hr, Category.id_comp]
    simpa only [sub_zero] using h.sub_eq_nullHomotopicMap.symm
  exact ⟨ShortComplex.Splitting.ofExactOfRetraction S hS.exact R hR hS.epi_g⟩

/-- An epic quasi-isomorphism of unbounded complexes of vector spaces admits
a chain splitting and its kernel admits a contracting homotopy. -/
theorem field_splitting (p : X ⟶ Y) [Epi p] [QuasiIso p] :
    (∃ (s : Y ⟶ X) (r : X ⟶ kernel p),
      s ≫ p = 𝟙 Y ∧ kernel.ι p ≫ r = 𝟙 (kernel p) ∧ r ≫ kernel.ι p + p ≫ s = 𝟙 X) ∧
      Nonempty (Homotopy (𝟙 (kernel p)) 0) := by
  have hS : (ShortComplex.kernelSequence p).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact p) inferInstance
      (inferInstance : Epi p)
  obtain ⟨h⟩ := contract (hS.acyclic_X₁ (inferInstance : QuasiIso p))
  obtain ⟨σ⟩ := split hS h
  exact ⟨⟨σ.s, σ.r, σ.s_g, σ.f_r, σ.id⟩, ⟨h⟩⟩

/-- Between complexes concentrated in degree zero, a monomorphism in degree
zero admits a chain retraction. -/
theorem degreeZero_splitMono {T : ChainComplex (ModuleCat.{u} k) ℤ} (a : X ⟶ T)
    (hX : ∀ i : ℤ, i ≠ 0 → IsZero (X.X i)) (hT : ∀ i : ℤ, i ≠ 0 → IsZero (T.X i))
    (hinj : Mono (a.f 0)) : IsSplitMono a := by
  have retracts (i : ℤ) : ∃ r : T.X i ⟶ X.X i, a.f i ≫ r = 𝟙 _ := by
    by_cases hi : i = 0
    · subst i
      have hS : (ShortComplex.cokernelSequence (a.f 0)).ShortExact :=
        ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact (a.f 0)) hinj
          inferInstance
      exact ⟨hS.splittingOfProjective.r, hS.splittingOfProjective.f_r⟩
    exact ⟨0, (hX i hi).eq_of_src _ _⟩
  choose r hr using retracts
  let R : T ⟶ X :=
    { f := r
      comm' := by
        intro i j hij
        change j + 1 = i at hij
        by_cases hi : i = 0
        · exact (hX j (by omega)).eq_of_tgt _ _
        exact (hT i hi).eq_of_src _ _ }
  exact ⟨⟨⟨R, HomologicalComplex.hom_ext _ _ hr⟩⟩⟩

end GlobalResolutions.Relative
