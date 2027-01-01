module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Two criteria for quasi-isomorphisms

* A chain map `φ` between cochain complexes of modules which is surjective in each degree is a
  quasi-isomorphism if each cocycle `x` with `φ x = 0` is the differential of an element `y` with
  `φ y = 0` (`GlobalResolutions.quasiIso_of_surjective`).
* Quasi-isomorphisms have the two-out-of-six property: if the compositions `α ≫ β` and `β ≫ γ` of
  consecutive chain maps are quasi-isomorphisms, then `α`, `β` and `γ` are quasi-isomorphisms
  (`GlobalResolutions.quasiIso_of_two_out_of_six`).
-/

@[expose] public section

open CategoryTheory HomologicalComplex

namespace GlobalResolutions

/-! ### Surjective chain maps -/

section Surjective

universe v u

variable {R : Type u} [Ring R] {K L : CochainComplex (ModuleCat.{v} R) ℤ}

/-- An element with the differential zero is a cocycle. -/
private theorem exists_iCycles_eq (K : CochainComplex (ModuleCat.{v} R) ℤ) {m n : ℤ}
    (h : m + 1 = n) {x : K.X m} (hx : K.d m n x = 0) : ∃ z : K.cycles m, K.iCycles m z = x := by
  have hS := ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk (K.iCycles m) (K.d m n) (K.iCycles_d m n))
    (K.cyclesIsKernel m n ((ComplexShape.up ℤ).next_eq' h))
  exact (ShortComplex.moduleCat_exact_iff _).1 hS x hx

/-- A cocycle with the class zero in the cohomology is a coboundary. -/
private theorem exists_toCycles_eq (K : CochainComplex (ModuleCat.{v} R) ℤ) {m n : ℤ}
    (h : m + 1 = n) {z : K.cycles n} (hz : K.homologyπ n z = 0) :
    ∃ x : K.X m, K.toCycles m n x = z := by
  have hS := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk (K.toCycles m n) (K.homologyπ n) (K.toCycles_comp_homologyπ m n))
    (K.homologyIsCokernel m n ((ComplexShape.up ℤ).prev_eq' h))
  exact (ShortComplex.moduleCat_exact_iff _).1 hS z hz

/-- Let `φ` be a chain map between cochain complexes of modules which is surjective in each degree.
Suppose that each cocycle `x` with `φ x = 0` is the differential of an element `y` with `φ y = 0`.
Then `φ` is a quasi-isomorphism. -/
theorem quasiIso_of_surjective (φ : K ⟶ L) (hφ : ∀ n, Function.Surjective (φ.f n))
    (h : ∀ m n k : ℤ, m + 1 = n → n + 1 = k → ∀ x : K.X n, K.d n k x = 0 → φ.f n x = 0 →
      ∃ y : K.X m, φ.f m y = 0 ∧ K.d m n y = x) : QuasiIso φ := by
  have hcomm (m n : ℤ) (x : K.X m) : L.d m n (φ.f m x) = φ.f n (K.d m n x) :=
    ConcreteCategory.congr_hom (φ.comm m n) x
  have hsq (m n k : ℤ) (x : K.X m) : K.d n k (K.d m n x) = 0 :=
    ConcreteCategory.congr_hom (K.d_comp_d m n k) x
  have hi (n : ℤ) (z : K.cycles n) : L.iCycles n (cyclesMap φ n z) = φ.f n (K.iCycles n z) :=
    ConcreteCategory.congr_hom (cyclesMap_i φ n) z
  have hπ (n : ℤ) (z : K.cycles n) :
      homologyMap φ n (K.homologyπ n z) = L.homologyπ n (cyclesMap φ n z) :=
    ConcreteCategory.congr_hom (homologyπ_naturality φ n) z
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).1 inferInstance c
    rw [hπ] at hc
    obtain ⟨y, hy⟩ := exists_toCycles_eq L (sub_add_cancel n 1) hc
    obtain ⟨x, rfl⟩ := hφ _ y
    have hy' : L.d (n - 1) n (φ.f (n - 1) x) = φ.f n (K.iCycles n z) :=
      (ConcreteCategory.congr_hom (L.toCycles_i (n - 1) n) _).symm.trans
        ((congrArg (L.iCycles n) hy).trans (hi n z))
    have hz : K.d n (n + 1) (K.iCycles n z) = 0 :=
      ConcreteCategory.congr_hom (K.iCycles_d n (n + 1)) z
    obtain ⟨w, _, hw⟩ := h (n - 1) n (n + 1) (sub_add_cancel n 1) rfl
      (K.iCycles n z - K.d (n - 1) n x) (by rw [map_sub, hz, hsq, sub_zero])
      (by rw [map_sub, ← hcomm, hy', sub_self])
    have hzw : K.toCycles (n - 1) n (w + x) = z := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).1 inferInstance
      refine (ConcreteCategory.congr_hom (K.toCycles_i (n - 1) n) (w + x)).trans ?_
      rw [map_add, hw, sub_add_cancel]
    rw [← hzw]
    exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ (n - 1) n) (w + x)
  · intro c
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ n)).1 inferInstance c
    obtain ⟨x, hx⟩ := hφ n (L.iCycles n z)
    have hz : L.d n (n + 1) (L.iCycles n z) = 0 :=
      ConcreteCategory.congr_hom (L.iCycles_d n (n + 1)) z
    obtain ⟨y, hy, hy'⟩ := h n (n + 1) (n + 1 + 1) rfl rfl (K.d n (n + 1) x) (hsq _ _ _ x)
      (by rw [← hcomm, hx, hz])
    obtain ⟨w, hw⟩ := exists_iCycles_eq K (m := n) rfl (x := x - y) (by rw [map_sub, hy', sub_self])
    refine ⟨K.homologyπ n w, ?_⟩
    rw [hπ]
    congr 1
    apply (ModuleCat.mono_iff_injective (L.iCycles n)).1 inferInstance
    rw [hi, hw, map_sub, hy, sub_zero, hx]

end Surjective

/-! ### The two-out-of-six property -/

section TwoOutOfSix

variable {C : Type*} [Category* C]

private theorem isIso_of_two_out_of_six {W X Y Z : C} {a : W ⟶ X} {b : X ⟶ Y} {c : Y ⟶ Z}
    (h : IsIso (a ≫ b)) (h' : IsIso (b ≫ c)) : IsIso b := by
  have : IsSplitMono b := .mk' ⟨c ≫ inv (b ≫ c), by rw [← Category.assoc, IsIso.hom_inv_id]⟩
  have : IsSplitEpi b := .mk' ⟨inv (a ≫ b) ≫ a, by rw [Category.assoc, IsIso.inv_hom_id]⟩
  exact isIso_of_mono_of_isSplitEpi b

variable [Limits.HasZeroMorphisms C] {ι : Type*} {c : ComplexShape ι}
  {K L M N : HomologicalComplex C c} [∀ i, K.HasHomology i] [∀ i, L.HasHomology i]
  [∀ i, M.HasHomology i] [∀ i, N.HasHomology i] {α : K ⟶ L} {β : L ⟶ M} {γ : M ⟶ N}

/-- If the compositions `α ≫ β` and `β ≫ γ` of consecutive chain maps are quasi-isomorphisms, then
`α`, `β` and `γ` are quasi-isomorphisms. -/
theorem quasiIso_of_two_out_of_six (h : QuasiIso (α ≫ β)) (h' : QuasiIso (β ≫ γ)) :
    QuasiIso α ∧ QuasiIso β ∧ QuasiIso γ := by
  have hβ : QuasiIso β := by
    refine (quasiIso_iff β).2 fun i => (quasiIsoAt_iff_isIso_homologyMap β i).2 ?_
    apply isIso_of_two_out_of_six (a := homologyMap α i) (c := homologyMap γ i)
    · rw [← homologyMap_comp]
      infer_instance
    · rw [← homologyMap_comp]
      infer_instance
  exact ⟨quasiIso_of_comp_right α β, hβ, quasiIso_of_comp_left β γ⟩

end TwoOutOfSix

end GlobalResolutions
