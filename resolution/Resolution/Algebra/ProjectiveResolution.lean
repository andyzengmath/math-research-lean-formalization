module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.IsTensorProduct

/-!
# Minimal resolutions by projective modules

Let `⋯ → P₂ → P₁ → P₀ → M → 0` be an exact sequence of modules over a commutative ring `R`, in which
all modules `Pᵢ` are projective. Assume that the images of all maps `Pᵢ₊₁ → Pᵢ` lie in `I Pᵢ` for an
ideal `I`. If `I` annihilates a module `N`, then the maps `N ⊗ Pᵢ₊₁ → N ⊗ Pᵢ` are zero
(`lTensor_eq_zero_of_mem_smul`), so the group `Torᵢ(N, M)` is isomorphic to `N ⊗ Pᵢ`
(`IsExactResolution.nonempty_tor_iso`). If `P_m` is the last nonzero module and `I P_m ≠ P_m`, then
the projective dimension of `M` is `m` (`IsExactResolution.projectiveDimension_eq`). The sequence
stays exact after the base change to a flat algebra (`IsExactResolution.baseChange`).

The file also contains a criterion for the base change along a surjective homomorphism of rings: a
surjective linear map `M → N` to a module over the quotient `A` of `R` is the base change of `M` to
`A` if its kernel is contained in `I M`, where `I` is the kernel of `R → A`
(`isBaseChange_of_surjective`).
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Resolution

variable {R : Type} [CommRing R] {P : ℕ → Type} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
  {M : Type} [AddCommGroup M] [Module R M] {d : ∀ i, P (i + 1) →ₗ[R] P i} {ε : P 0 →ₗ[R] M}

/-- The sequence `⋯ → P 2 → P 1 → P 0 → M → 0` with the maps `d i : P (i + 1) → P i` and
`ε : P 0 → M` is exact. -/
structure IsExactResolution (d : ∀ i, P (i + 1) →ₗ[R] P i) (ε : P 0 →ₗ[R] M) : Prop where
  /-- The map to `M` is surjective. -/
  surjective : Function.Surjective ε
  /-- The sequence is exact at `P 0`. -/
  exact_zero : Function.Exact (d 0) ε
  /-- The sequence is exact at all other terms. -/
  exact_succ : ∀ i, Function.Exact (d (i + 1)) (d i)

namespace IsExactResolution

/-- The chain complex of the modules `P i`. -/
def complex (h : IsExactResolution d ε) : ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of (fun i ↦ ModuleCat.of R (P i)) (fun i ↦ ModuleCat.ofHom (d i))
    fun i ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦ (h.exact_succ i).apply_apply_eq_zero v)

/-- The differentials of the chain complex are the maps of the sequence. -/
theorem complex_d (h : IsExactResolution d ε) (i : ℕ) :
    h.complex.d (i + 1) i = ModuleCat.ofHom (d i) :=
  ChainComplex.of_d (fun i ↦ ModuleCat.of R (P i)) (fun i ↦ ModuleCat.ofHom (d i)) i

/-- An exact sequence of projective modules that ends with `M` as a projective resolution of `M` in
the category of modules. -/
def toProjectiveResolution [∀ i, Module.Projective R (P i)] (h : IsExactResolution d ε) :
    ProjectiveResolution (ModuleCat.of R M) where
  complex := h.complex
  projective n := by
    change Projective (ModuleCat.of R (P n))
    exact ModuleCat.projective_of_categoryTheory_projective _
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨ModuleCat.ofHom ε, by
    rw [complex_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun v ↦ h.exact_zero.apply_apply_eq_zero v)⟩
  quasiIso := ⟨fun n ↦ by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · refine ⟨(ShortComplex.moduleCat_exact_iff _).mpr fun v hv ↦ ?_,
          (ModuleCat.epi_iff_surjective _).mpr h.surjective⟩
        obtain ⟨w, hw⟩ := (h.exact_zero v).mp hv
        exact ⟨w, (congrArg (fun f ↦ f.hom w) (h.complex_d 0)).trans hw⟩
      · exact h.complex.shape 0 0 (by simp)
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
        HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff]
      intro v hv
      obtain ⟨w, hw⟩ := (h.exact_succ n v).mp
        ((congrArg (fun f ↦ f.hom v) (h.complex_d n)).symm.trans hv)
      exact ⟨w, (congrArg (fun f ↦ f.hom w) (h.complex_d (n + 1))).trans hw⟩⟩

/-! ### The groups Tor -/

/-- The homology of a chain complex of modules with zero differentials is isomorphic to the terms of
the complex. -/
private theorem nonempty_homology_iso {K : ChainComplex (ModuleCat R) ℕ}
    (zero : ∀ i, K.d (i + 1) i = 0) (i : ℕ) : Nonempty (K.homology i ≅ K.X i) := by
  have d_eq_zero (j k : ℕ) : K.d j k = 0 := by
    by_cases h : k + 1 = j
    · subst h
      exact zero k
    · exact K.shape j k h
  exact ⟨(ShortComplex.LeftHomologyData.ofZeros (K.sc i) (d_eq_zero _ _)
    (d_eq_zero _ _)).homologyIso⟩

/-- **The groups Tor of a minimal resolution.** Let `⋯ → P 1 → P 0 → M → 0` be an exact sequence
with projective modules `P i`. If the maps `P (i + 1) → P i` become zero after the tensor product
with a module `N`, then `Torᵢ(N, M)` is isomorphic to `N ⊗ P i`. In Mathlib `Tor` is the left
derived functor of the tensor product in the second argument, so it is computed with a resolution of
`M`. -/
theorem nonempty_tor_iso [∀ i, Module.Projective R (P i)] (h : IsExactResolution d ε) (N : Type)
    [AddCommGroup N] [Module R N] (zero : ∀ i, (d i).lTensor N = 0) (i : ℕ) :
    Nonempty (((Tor (ModuleCat R) i).obj (ModuleCat.of R N)).obj (ModuleCat.of R M) ≅
      ModuleCat.of R (N ⊗[R] P i)) := by
  let F := (MonoidalCategory.tensoringLeft (ModuleCat R)).obj (ModuleCat.of R N)
  let Q := h.toProjectiveResolution
  obtain ⟨e⟩ := nonempty_homology_iso
    (K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex) (fun j ↦ by
      change F.map (Q.complex.d (j + 1) j) = 0
      rw [show Q.complex.d (j + 1) j = _ from h.complex_d j]
      exact ModuleCat.hom_ext (zero j)) i
  exact ⟨Q.isoLeftDerivedObj F i ≪≫ e⟩

/-! ### The projective dimension -/

/-- Dimension shifting along `0 → ker ε → Q → M → 0` for a projective module `Q`. -/
private theorem hasProjectiveDimensionLT_succ {Q : Type} [AddCommGroup Q] [Module R Q]
    [Module.Projective R Q] {ε : Q →ₗ[R] M} (surj : Function.Surjective ε) {k : ℕ}
    (small : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.ker ε)) k) :
    HasProjectiveDimensionLT (ModuleCat.of R M) (k + 1) := by
  have : Projective (ModuleCat.of R Q) := ModuleCat.projective_of_categoryTheory_projective _
  exact (LinearMap.shortExact_shortComplexKer surj).hasProjectiveDimensionLT_X₃ k small
    inferInstance

/-- Let `⋯ → P 1 → P 0 → M → 0` be an exact sequence in which the modules `P i` are projective, and
zero for `i > m`. Then the projective dimension of `M` is at most `m`. -/
theorem hasProjectiveDimensionLE [∀ i, Module.Projective R (P i)] (h : IsExactResolution d ε)
    {m : ℕ} (top : ∀ i, m < i → Subsingleton (P i)) :
    HasProjectiveDimensionLE (ModuleCat.of R M) m := by
  induction m generalizing P M with
  | zero =>
    have := top 1 one_pos
    have : Subsingleton (LinearMap.ker ε) := by
      refine ⟨fun v w ↦ Subtype.ext ?_⟩
      obtain ⟨v', hv⟩ := (h.exact_zero v.1).mp v.2
      obtain ⟨w', hw⟩ := (h.exact_zero w.1).mp w.2
      rw [← hv, ← hw, Subsingleton.elim v' w']
    exact hasProjectiveDimensionLT_succ h.surjective
      (ModuleCat.isZero_of_subsingleton _).hasProjectiveDimensionLT_zero
  | succ m ih =>
    let δ : P 1 →ₗ[R] LinearMap.ker ε :=
      (d 0).codRestrict _ fun v ↦ h.exact_zero.apply_apply_eq_zero v
    have hδ : IsExactResolution (P := fun i ↦ P (i + 1)) (fun i ↦ d (i + 1)) δ :=
      { surjective := fun v ↦ by
          obtain ⟨w, hw⟩ := (h.exact_zero v.1).mp v.2
          exact ⟨w, Subtype.ext hw⟩
        exact_zero := fun v ↦ Subtype.ext_iff.trans (h.exact_succ 0 v)
        exact_succ := fun i ↦ h.exact_succ (i + 1) }
    exact hasProjectiveDimensionLT_succ h.surjective (ih hδ fun i hi ↦ top (i + 1) (by lia))

/-- Let the projective dimension of `M` be less than `m`. Then `Ext` vanishes in degree `m`, so a
linear map `f : P m → N` that vanishes on the image of `P (m + 1)` is the composition of the map
`P m → P (m - 1)` with a linear map `P (m - 1) → N`. If all linear maps `P (m - 1) → N` vanish on
the image of `P m`, it follows that `f = 0`. For `m = 0` the module `M` is zero, so the map
`P 1 → P 0` is surjective, and again `f = 0`. -/
private theorem eq_zero_of_hasProjectiveDimensionLT [∀ i, Module.Projective R (P i)]
    (h : IsExactResolution d ε) {m : ℕ} (small : HasProjectiveDimensionLT (ModuleCat.of R M) m)
    {N : Type} [AddCommGroup N] [Module R N] {f : P m →ₗ[R] N} (hf : f ∘ₗ d m = 0)
    (vanish : ∀ i, i + 1 = m → ∀ (g : P i →ₗ[R] N) (v : P (i + 1)), g (d i v) = 0) : f = 0 := by
  cases m with
  | zero =>
    have := ModuleCat.subsingleton_of_isZero
      (isZero_of_hasProjectiveDimensionLT_zero (ModuleCat.of R M))
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨w, rfl⟩ := (h.exact_zero v).mp (Subsingleton.elim _ _)
    exact LinearMap.congr_fun hf w
  | succ m =>
    let Q := h.toProjectiveResolution
    have cocycle : Q.complex.d (m + 1 + 1) (m + 1) ≫ ModuleCat.ofHom f = 0 := by
      rw [show Q.complex.d (m + 1 + 1) (m + 1) = _ from h.complex_d (m + 1)]
      exact ModuleCat.hom_ext hf
    obtain ⟨g, hg⟩ := (Q.extMk_eq_zero_iff (Y := ModuleCat.of R N) (ModuleCat.ofHom f) (m + 1 + 1)
      rfl cocycle m rfl).mp (Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT _ (m + 1) le_rfl)
    rw [show Q.complex.d (m + 1) m = _ from h.complex_d m] at hg
    exact LinearMap.ext fun v ↦
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hg) v).symm.trans (vanish m rfl g.hom v)

/-- **The projective dimension of a module with a minimal resolution.** Let `⋯ → P 1 → P 0 → M → 0`
be an exact sequence with projective modules `P i` that are zero for `i > m`. Let the image of the
last map `P m → P (m - 1)` lie in `I P (m - 1)` for an ideal `I`; for `m = 0` this condition is
empty. If there is a nonzero linear map from `P m` to a module that is annihilated by `I`, in other
words if `I P m ≠ P m`, then the projective dimension of `M` is `m`. -/
theorem projectiveDimension_eq [∀ i, Module.Projective R (P i)] (h : IsExactResolution d ε) {m : ℕ}
    (top : ∀ i, m < i → Subsingleton (P i)) {I : Ideal R}
    (mem : ∀ i, i + 1 = m → ∀ v, d i v ∈ I • (⊤ : Submodule R (P i))) {N : Type} [AddCommGroup N]
    [Module R N] (hN : ∀ r ∈ I, ∀ y : N, r • y = 0) {f : P m →ₗ[R] N} (hf : f ≠ 0) :
    projectiveDimension (ModuleCat.of R M) = m := by
  refine le_antisymm ((projectiveDimension_le_iff _ _).mpr (h.hasProjectiveDimensionLE top))
    ((projectiveDimension_ge_iff _ _).mpr fun small ↦ hf ?_)
  have := top (m + 1) (Nat.lt_succ_self m)
  refine h.eq_zero_of_hasProjectiveDimensionLT small (LinearMap.ext fun v ↦ ?_) fun i hi g v ↦ ?_
  · rw [Subsingleton.elim v 0, map_zero, map_zero]
  · refine Submodule.smul_induction_on (p := fun q ↦ g q = 0) (mem i hi v) (fun r hr q _ ↦ ?_)
      fun q q' hq hq' ↦ ?_
    · rw [map_smul, hN r hr]
    · rw [map_add, hq, hq', add_zero]

/-! ### Base change -/

/-- The base change of an exact sequence `⋯ → P 1 → P 0 → M → 0` to a flat algebra `A` is exact.
Here the base change of `M` is given by a linear map `g : M → M'`. -/
theorem baseChange (h : IsExactResolution d ε) (A : Type) [CommRing A] [Algebra R A]
    [Module.Flat R A] {M' : Type} [AddCommGroup M'] [Module R M'] [Module A M']
    [IsScalarTower R A M'] {g : M →ₗ[R] M'} (hg : IsBaseChange A g) :
    IsExactResolution (P := fun i ↦ A ⊗[R] P i) (fun i ↦ (d i).baseChange A)
      (hg.equiv.toLinearMap ∘ₗ ε.baseChange A) where
  surjective := hg.equiv.surjective.comp (LinearMap.lTensor_surjective A h.surjective)
  exact_zero := fun v ↦ (map_eq_zero_iff hg.equiv hg.equiv.injective).trans
    (Module.Flat.lTensor_exact A h.exact_zero v)
  exact_succ := fun i ↦ Module.Flat.lTensor_exact A (h.exact_succ i)

end IsExactResolution

/-! ### Linear maps with values in the multiple of a module by an ideal -/

/-- If the image of `f : Q → Q'` lies in `I Q'` for an ideal `I` that annihilates `N`, then the map
`N ⊗ Q → N ⊗ Q'` is zero. -/
theorem lTensor_eq_zero_of_mem_smul {Q Q' N : Type} [AddCommGroup Q] [Module R Q]
    [AddCommGroup Q'] [Module R Q'] [AddCommGroup N] [Module R N] {I : Ideal R} {f : Q →ₗ[R] Q'}
    (hf : ∀ v, f v ∈ I • (⊤ : Submodule R Q')) (hN : ∀ r ∈ I, ∀ x : N, r • x = 0) :
    f.lTensor N = 0 := by
  refine TensorProduct.ext' fun x v ↦ ?_
  rw [LinearMap.lTensor_tmul, LinearMap.zero_apply]
  refine Submodule.smul_induction_on (p := fun q ↦ x ⊗ₜ[R] q = 0) (hf v) (fun r hr q _ ↦ ?_)
    fun q q' hq hq' ↦ ?_
  · rw [← TensorProduct.smul_tmul, hN r hr, TensorProduct.zero_tmul]
  · rw [TensorProduct.tmul_add, hq, hq', add_zero]

/-- Let the image of `f : Q → Q'` lie in `I Q'` for an ideal `I`, and let `I'` be an ideal of an
algebra `A` which contains the image of `I`. Then the image of the base change of `f` to `A` lies in
`I' (A ⊗ Q')`. -/
theorem baseChange_mem_smul {Q Q' : Type} [AddCommGroup Q] [Module R Q]
    [AddCommGroup Q'] [Module R Q'] {I : Ideal R} {f : Q →ₗ[R] Q'}
    (hf : ∀ v, f v ∈ I • (⊤ : Submodule R Q')) {A : Type} [CommRing A] [Algebra R A] {I' : Ideal A}
    (hI : ∀ r ∈ I, algebraMap R A r ∈ I') (t : A ⊗[R] Q) :
    f.baseChange A t ∈ I' • (⊤ : Submodule A (A ⊗[R] Q')) := by
  induction t using TensorProduct.inductionOn with
  | tmul a v =>
    rw [LinearMap.baseChange_tmul]
    refine Submodule.smul_induction_on (p := fun q ↦ a ⊗ₜ[R] q ∈ I' • ⊤) (hf v)
      (fun r hr q _ ↦ ?_) fun q q' hq hq' ↦ ?_
    · rw [← TensorProduct.smul_tmul, Algebra.smul_def, ← smul_eq_mul, ← TensorProduct.smul_tmul']
      exact Submodule.smul_mem_smul (hI r hr) trivial
    · rw [TensorProduct.tmul_add]
      exact add_mem hq hq'
  | add t t' ht ht' =>
    rw [map_add]
    exact add_mem ht ht'

/-! ### Base change along surjective homomorphisms -/

/-- Let `R → A` be a surjective homomorphism of rings with kernel `I`. A surjective `R`-linear map
from `M` to an `A`-module `N` whose kernel is contained in `I M` is the base change of `M` to
`A`. -/
theorem isBaseChange_of_surjective {A : Type} [CommRing A] [Algebra R A]
    (hA : Function.Surjective (algebraMap R A)) {N : Type} [AddCommGroup N] [Module R N]
    [Module A N] [IsScalarTower R A N] {f : M →ₗ[R] N} (surj : Function.Surjective f)
    (ker : LinearMap.ker f ≤ RingHom.ker (algebraMap R A) • (⊤ : Submodule R M)) :
    IsBaseChange A f := by
  let φ := (TensorProduct.isBaseChange R M A).lift f
  have value (m : M) : φ (1 ⊗ₜ m) = f m := (TensorProduct.isBaseChange R M A).lift_eq f m
  refine IsBaseChange.of_equiv (LinearEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero _).mpr
    fun t ht ↦ ?_, fun n ↦ ?_⟩) value
  · obtain ⟨m, rfl⟩ := TensorProduct.mk_surjective R M A hA t
    refine Submodule.smul_induction_on (p := fun m ↦ (1 : A) ⊗ₜ[R] m = 0)
      (ker ((value m).symm.trans ht)) (fun r hr q _ ↦ ?_) fun q q' hq hq' ↦ ?_
    · rw [← TensorProduct.smul_tmul, Algebra.smul_def, RingHom.mem_ker.mp hr, zero_mul,
        TensorProduct.zero_tmul]
    · rw [TensorProduct.tmul_add, hq, hq', add_zero]
  · obtain ⟨m, rfl⟩ := surj n
    exact ⟨1 ⊗ₜ m, value m⟩

end Resolution
