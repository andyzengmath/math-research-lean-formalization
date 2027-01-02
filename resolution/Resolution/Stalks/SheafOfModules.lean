module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Geometry.Manifold.Sheaf.Smooth
public import Mathlib.Topology.Sheaves.Abelian
public import Resolution.Stalks.Presentation
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Geometry.Manifold.Sheaf.LocallyRingedSpace

/-!
# Exact sequences of sheaves of modules

Let `𝓡` be a sheaf of commutative rings on a topological space `X`. The sheaves of modules over `𝓡`
form an abelian category. This file compares the exact sequences in this category with the exact
sequences of the stalks.

* A short complex of sheaves of modules is exact if and only if it is exact on the stalks at all
  points (`exact_iff_stalkLinearMap`), and a homomorphism is an epimorphism if and only if it is
  surjective on the stalks at all points (`epi_iff_stalkLinearMap_surjective`).
* Hence Lemma 2.2 of the paper holds for exact sequences in the category of sheaves of modules
  (`exists_resolution_kernel`), for example over the sheaf of smooth functions on a manifold
  (`exists_resolution_kernel_smooth`).

For the first statement it is enough that the functor from the sheaves of modules to the sheaves of
abelian groups is faithful and preserves kernels and cokernels, because the corresponding statement
for sheaves of abelian groups is known. A cokernel of sheaves of modules is the sheaf associated
with the cokernel of the presheaves of modules. The associated sheaf of a presheaf of modules is, as
a sheaf of abelian groups, the associated sheaf of the presheaf of abelian groups, and hence the
functor preserves cokernels.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace Resolution

section Colimits

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})

/-- The functor from the sheaves of modules to the sheaves of abelian groups preserves colimits. -/
private theorem sheafOfModules_preservesColimit {K : Type u} [SmallCategory K]
    (F : K ⥤ SheafOfModules.{u} R) :
    PreservesColimit F (SheafOfModules.toSheaf.{u} R) := by
  let L := PresheafOfModules.sheafification.{u} (𝟙 R.obj)
  have : PreservesColimitsOfShape K (L ⋙ SheafOfModules.toSheaf.{u} R) :=
    preservesColimitsOfShape_of_natIso (PresheafOfModules.sheafificationCompToSheaf (𝟙 R.obj)).symm
  have : PreservesColimitsOfShape K L :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).leftAdjoint_preservesColimits.1
  -- The diagram `F` is the diagram of associated sheaves of a diagram `G` of presheaves.
  let G := F ⋙ SheafOfModules.forget R
  have h : PreservesColimit (G ⋙ L) (SheafOfModules.toSheaf.{u} R) :=
    preservesColimit_of_preserves_colimit_cocone (isColimitOfPreserves L (colimit.isColimit G))
      (isColimitOfPreserves (L ⋙ SheafOfModules.toSheaf.{u} R) (colimit.isColimit G))
  let e : F ≅ G ⋙ L := Functor.isoWhiskerLeft F
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit).symm
  exact preservesColimit_of_iso_diagram _ e.symm

/-- The functor from the sheaves of modules to the sheaves of abelian groups is exact. -/
private theorem sheafOfModules_preservesHomology :
    (SheafOfModules.toSheaf.{u} R).PreservesHomology := by
  have : PreservesColimitsOfSize.{u, u} (SheafOfModules.toSheaf.{u} R) :=
    ⟨fun {K} _ ↦ ⟨fun {F} ↦ sheafOfModules_preservesColimit R F⟩⟩
  have : PreservesFiniteColimits (SheafOfModules.toSheaf.{u} R) :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  infer_instance

end Colimits

variable {X : TopCat.{u}}

/-- The sheaf of rings that underlies a sheaf of commutative rings. -/
abbrev ringSheaf (𝓡 : TopCat.Sheaf CommRingCat.{u} X) : TopCat.Sheaf RingCat.{u} X :=
  (sheafCompose (Opens.grothendieckTopology X) (forget₂ CommRingCat RingCat)).obj 𝓡

variable {𝓡 : TopCat.Sheaf CommRingCat.{u} X}

/-- **Exactness on the stalks.** Let `𝓡` be a sheaf of commutative rings. A short complex of sheaves
of modules over `𝓡` is exact in the abelian category of sheaves of modules if and only if it is
exact on the stalks at all points. -/
theorem exact_iff_stalkLinearMap (S : ShortComplex (SheafOfModules.{u} (ringSheaf 𝓡))) :
    S.Exact ↔ ∀ x : X, Function.Exact (stalkLinearMap (𝓡 := 𝓡.presheaf) S.f.val x)
      (stalkLinearMap (𝓡 := 𝓡.presheaf) S.g.val x) := by
  have := sheafOfModules_preservesHomology (ringSheaf 𝓡)
  rw [← ShortComplex.exact_map_iff_of_faithful S (SheafOfModules.toSheaf.{u} (ringSheaf 𝓡)),
    TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  exact forall_congr' fun x ↦ ShortComplex.ab_exact_iff_function_exact _

/-- A homomorphism of sheaves of modules is an epimorphism if and only if it is surjective on the
stalks at all points. -/
theorem epi_iff_stalkLinearMap_surjective {M N : SheafOfModules.{u} (ringSheaf 𝓡)} (φ : M ⟶ N) :
    Epi φ ↔ ∀ x : X, Function.Surjective (stalkLinearMap (𝓡 := 𝓡.presheaf) φ.val x) := by
  have h := ShortComplex.exact_iff_epi (ShortComplex.mk φ (0 : N ⟶ N) comp_zero) rfl
  rw [← h, exact_iff_stalkLinearMap]
  refine forall_congr' fun x ↦ ?_
  have zero (y) : stalkLinearMap (𝓡 := 𝓡.presheaf) (0 : N ⟶ N).val x y = 0 := by
    obtain ⟨V, hx, n, rfl⟩ := TopCat.Presheaf.exists_germ_eq N.val.presheaf y
    exact (stalkLinearMap_germ (𝓡 := 𝓡.presheaf) (0 : N ⟶ N).val x hx n).trans (map_zero _)
  exact ⟨fun h y ↦ (h y).mp (zero y), fun h y ↦ ⟨fun _ ↦ h y, fun _ ↦ zero y⟩⟩

/-- The stalks of a sheaf of modules that is zero are zero. -/
theorem subsingleton_stalk_of_isZero {M : SheafOfModules.{u} (ringSheaf 𝓡)} (h : IsZero M)
    (x : X) : Subsingleton ↑(TopCat.Presheaf.stalk M.val.presheaf x) :=
  AddCommGrpCat.subsingleton_of_isZero <| (SheafOfModules.toSheaf.{u} (ringSheaf 𝓡) ⋙
    TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map_isZero h

/-- **Kernels of surjections onto sheaves of modules with a finite resolution** (Lemma 2.2 of the
paper). Let `𝓡` be a sheaf of commutative rings on `X`, and let `0 → P_m → ⋯ → P₀ → M → 0` be an
exact sequence of sheaves of modules over `𝓡`, where the sheaves `Pᵢ` are locally free of finite
rank. In the statement there is a sheaf `Pᵢ` for every natural number `i`, and it is zero for
`i > m`. Let `φ` be an epimorphism from a sheaf of modules `F`, which is locally free of finite
rank, onto `M`, and let the stalk of `𝓡` at the point `p` be a local ring. Then on an open
neighborhood `V` of `p` the kernel of `φ` has a free resolution of length at most `max (m - 1) 0`:
there are sections `g` of `F` over `V` and matrices `D i` of sections of `𝓡` over `V` such that the
sequence `⋯ → 𝓡^{rank 1} → 𝓡^{rank 0} → F → M → 0` is exact on the stalks at all points of `V`, and
`rank i = 0` for `i > m - 1`. Hence `φ` extends to a resolution of `M` on `V` of length at most
`max m 1`. The subtraction in the statement is that of natural numbers. If `m = 0`, then the kernel
of `φ` is free on `V`, and the sections `g` are a basis.

The space `X` is the neighborhood of `p` on which the exact sequence and `φ` are given. For the
sheaf of smooth functions on a manifold see `exists_resolution_kernel_smooth`. -/
theorem exists_resolution_kernel {P : ℕ → SheafOfModules.{u} (ringSheaf 𝓡)}
    {M F : SheafOfModules.{u} (ringSheaf 𝓡)} {ε : P 0 ⟶ M} {d : ∀ i, P (i + 1) ⟶ P i} [Epi ε]
    (w₀ : d 0 ≫ ε = 0) (ex₀ : (ShortComplex.mk (d 0) ε w₀).Exact)
    (w : ∀ i, d (i + 1) ≫ d i = 0) (ex : ∀ i, (ShortComplex.mk (d (i + 1)) (d i) (w i)).Exact)
    {m : ℕ} (bound : ∀ i, m < i → IsZero (P i))
    (freeP : ∀ i, IsFiniteLocallyFree (𝓡 := 𝓡.presheaf) (P i).val)
    (freeF : IsFiniteLocallyFree (𝓡 := 𝓡.presheaf) F.val) (φ : F ⟶ M) [Epi φ]
    (p : X) [IsLocalRing (𝓡.presheaf.stalk p)] :
    ∃ (V : Opens X) (rank : ℕ → ℕ) (g : Fin (rank 0) → F.val.obj (op V))
      (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) (𝓡.presheaf.obj (op V))),
      p ∈ V ∧ (∀ i, m - 1 < i → rank i = 0) ∧ ∀ x : V,
        Function.Exact (sectionsStalkMap (𝓡 := 𝓡.presheaf) g x)
          (stalkLinearMap (𝓡 := 𝓡.presheaf) φ.val x) ∧
        Function.Exact (matrixStalkMap (D 0) x) (sectionsStalkMap (𝓡 := 𝓡.presheaf) g x) ∧
        ∀ i, Function.Exact (matrixStalkMap (D (i + 1)) x) (matrixStalkMap (D i) x) := by
  have h₁ := (epi_iff_stalkLinearMap_surjective ε).mp inferInstance
  have h₂ := (exact_iff_stalkLinearMap _).mp ex₀
  have h₃ (i : ℕ) := (exact_iff_stalkLinearMap _).mp (ex i)
  have h₄ := (epi_iff_stalkLinearMap_surjective φ).mp inferInstance
  have h₅ (i : ℕ) (hi : m < i) := subsingleton_stalk_of_isZero (bound i hi)
  have res : IsLocallyFreeResolution (𝓡 := 𝓡.presheaf) (𝓜 := M.val) (𝓟 := fun i ↦ (P i).val)
      ε.val fun i ↦ (d i).val := ⟨freeP, h₁, h₂, h₃⟩
  exact res.exists_kernel h₅ freeF φ.val p (h₄ p)

/-! ### Smooth functions -/

section Smooth

open scoped Manifold

variable {E H : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]

/-- The sheaf of the smooth real functions on the manifold `X`. -/
local notation "𝓒" => smoothSheafCommRing I 𝓘(ℝ) X ℝ

/-- **Lemma 2.2 of the paper for smooth functions.** The stalks of the sheaf of smooth functions on
a manifold `X` are local rings, and so `exists_resolution_kernel` applies to this sheaf at every
point of `X`. The changes of charts need not be smooth. -/
theorem exists_resolution_kernel_smooth {P : ℕ → SheafOfModules.{0} (ringSheaf 𝓒)}
    {M F : SheafOfModules.{0} (ringSheaf 𝓒)} {ε : P 0 ⟶ M} {d : ∀ i, P (i + 1) ⟶ P i} [Epi ε]
    (w₀ : d 0 ≫ ε = 0) (ex₀ : (ShortComplex.mk (d 0) ε w₀).Exact)
    (w : ∀ i, d (i + 1) ≫ d i = 0) (ex : ∀ i, (ShortComplex.mk (d (i + 1)) (d i) (w i)).Exact)
    {m : ℕ} (bound : ∀ i, m < i → IsZero (P i))
    (freeP : ∀ i, IsFiniteLocallyFree (𝓡 := (𝓒).presheaf) (P i).val)
    (freeF : IsFiniteLocallyFree (𝓡 := (𝓒).presheaf) F.val) (φ : F ⟶ M) [Epi φ] (p : X) :
    ∃ (V : Opens X) (rank : ℕ → ℕ) (g : Fin (rank 0) → F.val.obj (op V))
      (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) ((𝓒).presheaf.obj (op V))),
      p ∈ V ∧ (∀ i, m - 1 < i → rank i = 0) ∧ ∀ x : V,
        Function.Exact (sectionsStalkMap (𝓡 := (𝓒).presheaf) g x)
          (stalkLinearMap (𝓡 := (𝓒).presheaf) φ.val x) ∧
        Function.Exact (matrixStalkMap (D 0) x) (sectionsStalkMap (𝓡 := (𝓒).presheaf) g x) ∧
        ∀ i, Function.Exact (matrixStalkMap (D (i + 1)) x) (matrixStalkMap (D i) x) :=
  exists_resolution_kernel w₀ ex₀ w ex bound freeP freeF φ p

end Smooth

end Resolution
