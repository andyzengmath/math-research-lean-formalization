module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels

@[expose] public section

/-!
# Pullbacks of epic quasi-isomorphisms

The base-change argument in Theorem 5.2 works for unbounded chain complexes
in any abelian category.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace GlobalResolutions.Relative

variable {V : Type*} [Category* V] [Abelian V]
  {X Y Z W : ChainComplex V ℤ}

/-- Both adjacent homology groups of the kernel vanish, so exactness makes
the map on homology both monic and epic. -/
private theorem quasiIso_iff_acyclic_kernel (f : X ⟶ Y) [Epi f] :
    QuasiIso f ↔ (kernel f).Acyclic := by
  have hS : (ShortComplex.kernelSequence f).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact f) inferInstance ‹Epi f›
  refine ⟨hS.acyclic_X₁, fun hK => ?_⟩
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Mono (homologyMap f n) :=
    (hS.homology_exact₂ n).mono_g ((hK n).isZero_homology.eq_of_src _ _)
  have hn : (ComplexShape.down ℤ).Rel n (n - 1) :=
    ComplexShape.down_mk _ _ (sub_add_cancel n 1)
  have : Epi (homologyMap f n) :=
    (hS.homology_exact₃ n (n - 1) hn).epi_f ((hK (n - 1)).isZero_homology.eq_of_tgt _ _)
  apply isIso_of_mono_of_epi

/-- Pullback along any chain map preserves epic quasi-isomorphisms. -/
theorem epic_pullback {f : X ⟶ Y} {g : X ⟶ Z} {i : Y ⟶ W} {p : Z ⟶ W}
    (h : IsPullback f g i p) [Epi p] [QuasiIso p] : Epi f ∧ QuasiIso f := by
  have hf : Epi f := Abelian.epi_fst_of_isLimit i p h.isLimit
  have := isIso_kernel_map_of_isPullback h
  let e : kernel f ≅ kernel p := asIso (kernel.map f p g i h.w)
  have hK := (quasiIso_iff_acyclic_kernel p).mp ‹QuasiIso p›
  exact ⟨hf, (quasiIso_iff_acyclic_kernel f).mpr fun n => (hK n).of_iso e.symm⟩

/-- Between contractible complexes every map has the zero map as a homotopy inverse. -/
theorem quasiIso_of_contractible (f : X ⟶ Y) (hx : Homotopy (𝟙 X) 0)
    (hy : Homotopy (𝟙 Y) 0) : QuasiIso f := by
  let e : HomotopyEquiv X Y :=
    { hom := f
      inv := 0
      homotopyHomInvId := by simpa only [comp_zero] using hx.symm
      homotopyInvHomId := by simpa only [zero_comp] using hy.symm }
  exact e.quasiIso_hom

end GlobalResolutions.Relative
