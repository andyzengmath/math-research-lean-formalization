module

public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits

/-!
# Homomorphisms between the stalks of modules over a sheaf of rings

Let `𝓡` be a presheaf of commutative rings on a topological space `X`, and let `𝓜` be a presheaf of
modules over `𝓡`. Let `V` be an open subset of `X`. A homomorphism from the free module `𝓡ⁿ` to `𝓜`
on `V` is given by `n` sections of `𝓜` over `V`, and a homomorphism from `𝓡ⁿ` to `𝓡ᵐ` on `V` is
given by a matrix of sections of `𝓡` over `V`. This file describes the homomorphisms between the
stalks at the points of `V`.

* `sectionsStalkMap f x`, `matrixStalkMap A x` and `stalkLinearMap φ x` are the homomorphisms
  between the stalks at `x` that are defined by sections `f₁, …, f_n` of `𝓜`, by a matrix `A` of
  sections of `𝓡` and by a homomorphism `φ` of presheaves of modules.
* Every finite family of elements of the stalk at `p` comes from sections over a neighborhood of `p`
  (`exists_sections_germ_eq`), and two finite families of sections with the same germs at `p` have
  the same germs at all points near `p` (`exists_forall_germ_eq`).
* Hence a homomorphism from `𝓡ⁿ` to `𝓜` lifts near `p` to `𝓡ᵐ` along every homomorphism from `𝓡ᵐ` to
  `𝓜` that is surjective on the stalks at `p` (`exists_matrixStalkMap_comp_eq`).
* The sections `e₁, …, e_n` are a basis of `𝓜` on `V` if the homomorphism from `𝓡ⁿ` to `𝓜` is
  bijective on the stalks at all points of `V` (`IsBasisOn`), and `𝓜` is locally free of finite rank
  if every point of `X` has a neighborhood with a finite basis (`IsFiniteLocallyFree`). For sheaves
  this is the usual definition: over every open subset `W` of `V`, every section of `𝓜` is a
  combination of the sections `eᵢ`, and the coefficients are unique sections of `𝓡` over `W`
  (`isBasisOn_iff_existsUnique`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped Matrix

universe u

namespace Resolution

/-! ### Sections and germs -/

section Germs

open Limits

variable {C : Type*} [Category.{u} C] [HasColimits C] {FC : C → C → Type*} {CC : C → Type u}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{u} C FC]
  [PreservesFilteredColimits (forget C)] {X : TopCat.{u}} {ι : Type*} [Finite ι]

/-- Every finite family of elements of the stalk at `p` comes from sections over every sufficiently
small open neighborhood of `p`. -/
theorem exists_sections_germ_eq (F : X.Presheaf C) {p : X} (g : ι → ToType (F.stalk p)) :
    ∃ U : Opens X, p ∈ U ∧ ∀ (V : Opens X) (hp : p ∈ V), V ≤ U →
      ∃ s : ι → ToType (F.obj (op V)), ∀ i, F.germ V p hp (s i) = g i := by
  choose W hW s hs using fun i ↦ F.exists_germ_eq (g i)
  refine ⟨⟨⋂ i, (W i : Set X), isOpen_iInter_of_finite fun i ↦ (W i).isOpen⟩,
    Set.mem_iInter.mpr hW, fun V hp le ↦ ?_⟩
  have le' (i : ι) : V ≤ W i := fun x hx ↦ Set.mem_iInter.mp (le hx) i
  exact ⟨fun i ↦ F.map (homOfLE (le' i)).op (s i), fun i ↦ (F.germ_res_apply _ _ _ _).trans (hs i)⟩

/-- If two finite families of sections have the same germs at `p`, then they have the same germs at
all points near `p`. -/
theorem exists_forall_germ_eq (F : X.Presheaf C) {V : Opens X} {p : X} (hp : p ∈ V)
    {s t : ι → ToType (F.obj (op V))} (h : ∀ i, F.germ V p hp (s i) = F.germ V p hp (t i)) :
    ∃ U : Opens X, p ∈ U ∧ ∀ (x : X) (hx : x ∈ V), x ∈ U →
      ∀ i, F.germ V x hx (s i) = F.germ V x hx (t i) := by
  choose W hW i₁ i₂ e using fun i ↦ F.germ_eq p hp hp _ _ (h i)
  exact ⟨⟨⋂ i, (W i : Set X), isOpen_iInter_of_finite fun i ↦ (W i).isOpen⟩,
    Set.mem_iInter.mpr hW, fun x hx hU i ↦
      F.germ_ext (W i) (Set.mem_iInter.mp hU i) (i₁ i) (i₂ i) (e i)⟩

end Germs

variable {X : TopCat.{u}} {𝓡 : X.Presheaf CommRingCat.{u}}
  {𝓜 𝓝 : PresheafOfModules.{u} (𝓡 ⋙ forget₂ CommRingCat RingCat)} {V V' : Opens X} {m n : ℕ}

/-- Every matrix over the stalk at `p` comes from a matrix of sections over every sufficiently small
open neighborhood of `p`. -/
theorem exists_matrix_germ_eq {a b : Type*} [Finite a] [Finite b] {p : X}
    (B : Matrix a b (𝓡.stalk p)) :
    ∃ U : Opens X, p ∈ U ∧ ∀ (V : Opens X) (hp : p ∈ V), V ≤ U →
      ∃ B' : Matrix a b (𝓡.obj (op V)), B'.map (𝓡.germ V p hp).hom = B := by
  obtain ⟨U, hU, h⟩ := exists_sections_germ_eq 𝓡 fun x : a × b ↦ B x.1 x.2
  refine ⟨U, hU, fun V hp le ↦ ?_⟩
  obtain ⟨s, hs⟩ := h V hp le
  exact ⟨Matrix.of fun i j ↦ s (i, j), Matrix.ext fun i j ↦ hs (i, j)⟩

/-- If two matrices of sections are equal over the stalk at `p`, then they are equal over the stalks
at all points near `p`. -/
theorem exists_forall_matrix_germ_eq {a b : Type*} [Finite a] [Finite b] {p : X} (hp : p ∈ V)
    {B B' : Matrix a b (𝓡.obj (op V))}
    (h : B.map (𝓡.germ V p hp).hom = B'.map (𝓡.germ V p hp).hom) :
    ∃ U : Opens X, p ∈ U ∧ ∀ (x : X) (hx : x ∈ V), x ∈ U →
      B.map (𝓡.germ V x hx).hom = B'.map (𝓡.germ V x hx).hom := by
  obtain ⟨U, hU, h⟩ := exists_forall_germ_eq 𝓡 hp (s := fun x : a × b ↦ B x.1 x.2)
    (t := fun x ↦ B' x.1 x.2) fun x ↦ congrFun (congrFun h x.1) x.2
  exact ⟨U, hU, fun x hx hU ↦ Matrix.ext fun i j ↦ h x hx hU (i, j)⟩

/-! ### Homomorphisms between the stalks -/

/-- A matrix `A` of sections of `𝓡` over `V` defines a homomorphism from `𝓡ⁿ` to `𝓡ᵐ` on `V`. This
is the homomorphism between the stalks at the point `x` of `V`. -/
def matrixStalkMap (A : Matrix (Fin m) (Fin n) (𝓡.obj (op V))) (x : V) :
    (Fin n → 𝓡.stalk (x : X)) →ₗ[𝓡.stalk (x : X)] (Fin m → 𝓡.stalk (x : X)) :=
  (A.map (𝓡.germ V x x.2).hom).mulVecLin

/-- The sections `f₁, …, f_n` of `𝓜` over `V` define a homomorphism from `𝓡ⁿ` to `𝓜` on `V`. This
is the homomorphism between the stalks at the point `x` of `V`. It sends `g` to `∑ gᵢ fᵢ`. -/
def sectionsStalkMap (f : Fin n → 𝓜.obj (op V)) (x : V) :
    (Fin n → 𝓡.stalk (x : X)) →ₗ[𝓡.stalk (x : X)] ↑(TopCat.Presheaf.stalk 𝓜.presheaf (x : X)) :=
  Fintype.linearCombination _ fun i ↦ TopCat.Presheaf.germ 𝓜.presheaf V x x.2 (f i)

/-- A homomorphism `φ` of presheaves of modules over `𝓡` induces a homomorphism between the stalks
at the point `x`. -/
def stalkLinearMap (φ : 𝓜 ⟶ 𝓝) (x : X) :
    ↑(TopCat.Presheaf.stalk 𝓜.presheaf x) →ₗ[𝓡.stalk x]
      ↑(TopCat.Presheaf.stalk 𝓝.presheaf x) where
  toFun := (TopCat.Presheaf.stalkFunctor Ab x).map ((PresheafOfModules.toPresheaf _).map φ)
  map_add' := map_add _
  map_smul' r m := by
    obtain ⟨U, hU, r, rfl⟩ := 𝓡.exists_germ_eq r
    obtain ⟨W, le, hW, m, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq 𝓜.presheaf m hU
    rw [← 𝓡.germ_res_apply (homOfLE le) x hW r]
    have h := TopCat.Presheaf.stalkFunctor_map_germ_apply W x hW
      ((PresheafOfModules.toPresheaf _).map φ)
    refine ((congrArg _ (𝓜.germ_smul x W hW _ m).symm).trans (h _)).trans ?_
    refine Eq.trans ?_ (congrArg (_ • ·) (h m).symm)
    refine Eq.trans ?_ (𝓝.germ_smul x W hW _ (φ.app (op W) m))
    exact congrArg _ ((φ.app (op W)).hom.map_smul _ _)

/-- The restriction of a matrix to a smaller open set defines the same maps on the stalks. -/
theorem matrixStalkMap_res (le : V' ≤ V) (A : Matrix (Fin m) (Fin n) (𝓡.obj (op V))) (x : V') :
    matrixStalkMap (A.map (𝓡.map (homOfLE le).op).hom) x = matrixStalkMap A ⟨x, le x.2⟩ := by
  unfold matrixStalkMap
  congr 1
  ext i j
  exact 𝓡.germ_res_apply (homOfLE le) x x.2 (A i j)

/-- The restrictions of sections to a smaller open set define the same maps on the stalks. -/
theorem sectionsStalkMap_res (le : V' ≤ V) (f : Fin n → 𝓜.obj (op V)) (x : V') :
    sectionsStalkMap (𝓡 := 𝓡) (fun i ↦ 𝓜.map (homOfLE le).op (f i)) x =
      sectionsStalkMap f ⟨x, le x.2⟩ := by
  unfold sectionsStalkMap
  congr 1
  ext i
  exact TopCat.Presheaf.germ_res_apply 𝓜.presheaf (homOfLE le) x x.2 (f i)

/-- The homomorphism that is defined by the sections `f₁, …, f_n` sends the `j`-th vector of the
standard basis to the germ of `f_j`. -/
theorem sectionsStalkMap_single (f : Fin n → 𝓜.obj (op V)) (x : V) (j : Fin n) :
    sectionsStalkMap (𝓡 := 𝓡) f x (Pi.single j 1) =
      TopCat.Presheaf.germ 𝓜.presheaf V x x.2 (f j) :=
  (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)

/-- The homomorphism between the stalks sends the germ of a section to the germ of its image. -/
theorem stalkLinearMap_germ (φ : 𝓜 ⟶ 𝓝) (x : X) (hx : x ∈ V) (f : 𝓜.obj (op V)) :
    stalkLinearMap φ x (TopCat.Presheaf.germ 𝓜.presheaf V x hx f) =
      TopCat.Presheaf.germ 𝓝.presheaf V x hx (φ.app (op V) f) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply V x hx ((PresheafOfModules.toPresheaf _).map φ) f

/-- The composition of the homomorphism from `𝓡ⁿ` to `𝓡ᵐ` that is defined by a matrix `A` and the
homomorphism from `𝓡ᵐ` to `𝓜` that is defined by the sections `f₁, …, f_m` is the homomorphism that
is defined by the `n` sections `∑ᵢ Aᵢⱼ fᵢ`. -/
theorem sectionsStalkMap_comp_matrixStalkMap (f : Fin m → 𝓜.obj (op V))
    (A : Matrix (Fin m) (Fin n) (𝓡.obj (op V))) (x : V) :
    sectionsStalkMap f x ∘ₗ matrixStalkMap A x =
      sectionsStalkMap (fun j ↦ ∑ i, A i j • f i) x := by
  have sum (j : Fin n) : TopCat.Presheaf.germ 𝓜.presheaf V x x.2 (∑ i, A i j • f i) =
      ∑ i, 𝓡.germ V x x.2 (A i j) • TopCat.Presheaf.germ 𝓜.presheaf V x x.2 (f i) :=
    (map_sum (TopCat.Presheaf.germ 𝓜.presheaf V x x.2).hom _ _).trans
      (Finset.sum_congr rfl fun i _ ↦ 𝓜.germ_smul (x : X) V x.2 (A i j) (f i))
  ext j
  refine Eq.trans ?_ ((sectionsStalkMap_single _ x j).trans (sum j)).symm
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.single_apply, matrixStalkMap,
    Matrix.mulVecLin_apply, Matrix.mulVec_single_one, sectionsStalkMap,
    Fintype.linearCombination_apply]
  rfl

/-- The composition of the homomorphism from `𝓡ⁿ` to `𝓜` that is defined by the sections
`f₁, …, f_n` and a homomorphism `φ` from `𝓜` to `𝓝` is the homomorphism that is defined by the
sections `φ f₁, …, φ f_n`. -/
theorem stalkLinearMap_comp_sectionsStalkMap (φ : 𝓜 ⟶ 𝓝) (f : Fin n → 𝓜.obj (op V)) (x : V) :
    stalkLinearMap φ x ∘ₗ sectionsStalkMap f x =
      sectionsStalkMap (fun i ↦ φ.app (op V) (f i)) x := by
  ext i
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.single_apply,
    sectionsStalkMap_single, sectionsStalkMap_single, stalkLinearMap_germ]

/-- **Lifts of homomorphisms.** Let the sections `e₁, …, e_m` of `𝓜` over `V` generate the stalk at
the point `p` of `V`, and let `f₁, …, f_n` be sections of `𝓜` over `V`. Over every sufficiently
small open neighborhood of `p` there is a matrix `A` of sections of `𝓡` with `f_j = ∑ Aᵢⱼ eᵢ` in the
stalks at all points of this neighborhood. -/
theorem exists_matrixStalkMap_comp_eq {p : X} (hp : p ∈ V) (e : Fin m → 𝓜.obj (op V))
    (surj : Function.Surjective (sectionsStalkMap e ⟨p, hp⟩)) (f : Fin n → 𝓜.obj (op V)) :
    ∃ U : Opens X, p ∈ U ∧ ∀ (W : Opens X) (le : W ≤ V), W ≤ U →
      ∃ A : Matrix (Fin m) (Fin n) (𝓡.obj (op W)), ∀ x : W,
        sectionsStalkMap e ⟨x, le x.2⟩ ∘ₗ matrixStalkMap A x = sectionsStalkMap f ⟨x, le x.2⟩ := by
  choose a ha using fun j ↦ surj (sectionsStalkMap f ⟨p, hp⟩ (Pi.single j 1))
  obtain ⟨U₁, hU₁, lift⟩ := exists_matrix_germ_eq (Matrix.of fun i j ↦ a j i)
  have hW : p ∈ V ⊓ U₁ := ⟨hp, hU₁⟩
  have le₁ : V ⊓ U₁ ≤ V := inf_le_left
  obtain ⟨A, hA⟩ := lift (V ⊓ U₁) hW inf_le_right
  let e' (i : Fin m) : 𝓜.obj (op (V ⊓ U₁)) := 𝓜.map (homOfLE le₁).op (e i)
  let f' (j : Fin n) : 𝓜.obj (op (V ⊓ U₁)) := 𝓜.map (homOfLE le₁).op (f j)
  obtain ⟨U₂, hU₂, eq⟩ := exists_forall_germ_eq 𝓜.presheaf hW
      (s := fun j ↦ ∑ i, A i j • e' i) (t := f') fun j ↦ by
    have h := LinearMap.congr_fun (sectionsStalkMap_comp_matrixStalkMap e' A ⟨p, hW⟩)
      (Pi.single j 1)
    rw [sectionsStalkMap_single, LinearMap.comp_apply, sectionsStalkMap_res le₁] at h
    refine h.symm.trans (Eq.trans ?_ (sectionsStalkMap_single f' ⟨p, hW⟩ j))
    rw [sectionsStalkMap_res le₁, ← ha, matrixStalkMap, hA, Matrix.mulVecLin_apply,
      Matrix.mulVec_single_one]
    rfl
  refine ⟨V ⊓ U₁ ⊓ U₂, ⟨hW, hU₂⟩, fun W le hWU ↦
    ⟨A.map (𝓡.map (homOfLE (hWU.trans inf_le_left)).op).hom, fun x ↦ ?_⟩⟩
  have hx : (x : X) ∈ V ⊓ U₁ := (hWU x.2).1
  have h := sectionsStalkMap_comp_matrixStalkMap e' A ⟨x, hx⟩
  rw [sectionsStalkMap_res le₁] at h
  rw [matrixStalkMap_res (hWU.trans inf_le_left)]
  refine h.trans (Eq.trans ?_ (sectionsStalkMap_res le₁ f ⟨x, hx⟩))
  exact congrArg (Fintype.linearCombination _) (funext (eq x hx (hWU x.2).2))

/-! ### Locally free modules -/

/-- The sections `e₁, …, e_n` of `𝓜` over `V` are a basis of `𝓜` on `V`: the homomorphism from `𝓡ⁿ`
to `𝓜` that they define is bijective on the stalks at all points of `V`. -/
def IsBasisOn (e : Fin n → 𝓜.obj (op V)) : Prop :=
  ∀ x : V, Function.Bijective (sectionsStalkMap e x)

/-- The restrictions of a basis to a smaller open set are a basis. -/
theorem IsBasisOn.res {e : Fin n → 𝓜.obj (op V)} (h : IsBasisOn e) (le : V' ≤ V) :
    IsBasisOn (𝓜 := 𝓜) (V := V') fun i ↦ 𝓜.map (homOfLE le).op (e i) := fun x ↦ by
  rw [sectionsStalkMap_res le]
  exact h ⟨x, le x.2⟩

/-- The module `𝓜` is locally free of finite rank: every point has an open neighborhood on which `𝓜`
has a finite basis. The rank may depend on the point. If `𝓜` is only a presheaf, this is a statement
about the associated sheaf, which has the same stalks. Mathlib's predicate
`SheafOfModules.IsLocallyFree` for sheaves of modules on a site has no condition on the rank. It is
not compared with this definition. -/
def IsFiniteLocallyFree (𝓜 : PresheafOfModules.{u} (𝓡 ⋙ forget₂ CommRingCat RingCat)) : Prop :=
  ∀ x : X, ∃ (V : Opens X) (n : ℕ) (e : Fin n → 𝓜.obj (op V)), x ∈ V ∧ IsBasisOn e

variable {W : Opens X}

/-- The combination `∑ gᵢ eᵢ` of sections over `V` with coefficients over the open subset `W`. -/
private abbrev modules_comb (le : W ≤ V) (e : Fin n → 𝓜.obj (op V)) (g : Fin n → 𝓡.obj (op W)) :
    𝓜.obj (op W) :=
  ∑ i, g i • (𝓜.map (homOfLE le).op (e i) : 𝓜.obj (op W))

/-- The germs of a combination. -/
private theorem modules_germ_comb (le : W ≤ V) (e : Fin n → 𝓜.obj (op V))
    (g : Fin n → 𝓡.obj (op W)) (x : X) (hx : x ∈ W) :
    TopCat.Presheaf.germ 𝓜.presheaf W x hx (modules_comb le e g) =
      sectionsStalkMap e ⟨x, le hx⟩ fun i ↦ 𝓡.germ W x hx (g i) := by
  refine (map_sum (TopCat.Presheaf.germ 𝓜.presheaf W x hx).hom _ _).trans ?_
  rw [sectionsStalkMap, Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun i _ ↦ (𝓜.germ_smul x W hx (g i) _).trans ?_
  exact congrArg _ (TopCat.Presheaf.germ_res_apply 𝓜.presheaf (homOfLE le) x hx (e i))

/-- **Bases of sheaves of modules.** Let `𝓡` and `𝓜` be sheaves. The sections `e₁, …, e_n` of `𝓜`
over `V` are a basis of `𝓜` on `V` if and only if, over every open subset `W` of `V`, every section
`s` of `𝓜` is a combination `∑ gᵢ eᵢ` with unique sections `gᵢ` of `𝓡` over `W`. -/
theorem isBasisOn_iff_existsUnique (h𝓡 : 𝓡.IsSheaf) (h𝓜 : TopCat.Presheaf.IsSheaf 𝓜.presheaf)
    (e : Fin n → 𝓜.obj (op V)) :
    IsBasisOn e ↔ ∀ (W : Opens X) (le : W ≤ V) (s : 𝓜.obj (op W)),
      ∃! g : Fin n → 𝓡.obj (op W),
        ∑ i, g i • (𝓜.map (homOfLE le).op (e i) : 𝓜.obj (op W)) = s := by
  change IsBasisOn e ↔ ∀ (W : Opens X) (le : W ≤ V) (s : 𝓜.obj (op W)),
    ∃! g : Fin n → 𝓡.obj (op W), modules_comb le e g = s
  constructor
  · intro h W le s
    -- Near every point of `W` the section `s` is a combination of the sections `eᵢ`.
    have near (x : W) : ∃ U : Opens X, (x : X) ∈ U ∧ ∃ (leU : U ≤ W) (g : Fin n → 𝓡.obj (op U)),
        ∀ (z : X) (hz : z ∈ U), sectionsStalkMap e ⟨z, le (leU hz)⟩ (fun i ↦ 𝓡.germ U z hz (g i)) =
          TopCat.Presheaf.germ 𝓜.presheaf W z (leU hz) s := by
      obtain ⟨v, hv⟩ := (h ⟨x, le x.2⟩).surjective (TopCat.Presheaf.germ 𝓜.presheaf W x x.2 s)
      obtain ⟨U₁, hU₁, lift⟩ := exists_sections_germ_eq 𝓡 v
      have hx : (x : X) ∈ W ⊓ U₁ := ⟨x.2, hU₁⟩
      have le₁ : W ⊓ U₁ ≤ W := inf_le_left
      obtain ⟨g, hg⟩ := lift (W ⊓ U₁) hx inf_le_right
      obtain ⟨U₂, hU₂, eq⟩ := exists_forall_germ_eq 𝓜.presheaf hx
        (s := fun _ : Unit ↦ modules_comb (le₁.trans le) e g)
        (t := fun _ ↦ 𝓜.presheaf.map (homOfLE le₁).op s) fun _ ↦
          (modules_germ_comb (le₁.trans le) e g x hx).trans ((congrArg _ (funext hg)).trans
            (hv.trans (TopCat.Presheaf.germ_res_apply 𝓜.presheaf (homOfLE le₁) x hx s).symm))
      have le₂ : W ⊓ U₁ ⊓ U₂ ≤ W ⊓ U₁ := inf_le_left
      refine ⟨W ⊓ U₁ ⊓ U₂, ⟨hx, hU₂⟩, le₂.trans le₁, fun i ↦ 𝓡.map (homOfLE le₂).op (g i),
        fun z hz ↦ ?_⟩
      refine (congrArg _ (funext fun i ↦ 𝓡.germ_res_apply (homOfLE le₂) z hz (g i))).trans ?_
      exact (modules_germ_comb (le₁.trans le) e g z hz.1).symm.trans ((eq z hz.1 hz.2 ()).trans
        (TopCat.Presheaf.germ_res_apply 𝓜.presheaf (homOfLE le₁) z hz.1 s))
    choose U hU leU g hg using near
    -- The coefficients agree on the intersections, and hence they define sections over `W`.
    have cover : W ≤ iSup U := fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hU ⟨x, hx⟩⟩
    have glue (i : Fin n) : ∃ t : 𝓡.obj (op W), ∀ x : W, 𝓡.map (homOfLE (leU x)).op t = g x i := by
      refine (TopCat.Sheaf.existsUnique_gluing' ⟨𝓡, h𝓡⟩ U W (fun x ↦ homOfLE (leU x)) cover
        (fun x ↦ g x i) fun x y ↦ ?_).exists
      refine TopCat.Presheaf.section_ext ⟨𝓡, h𝓡⟩ _ _ _ fun z hz ↦ ?_
      refine (𝓡.germ_res_apply _ z hz _).trans (Eq.trans ?_ (𝓡.germ_res_apply _ z hz _).symm)
      exact congrFun ((h ⟨z, le (leU x hz.1)⟩).injective ((hg x z hz.1).trans (hg y z hz.2).symm)) i
    choose t ht using glue
    have eq : modules_comb le e t = s := by
      refine TopCat.Presheaf.section_ext ⟨𝓜.presheaf, h𝓜⟩ _ _ _ fun z hz ↦ ?_
      refine (modules_germ_comb le e t z hz).trans (Eq.trans ?_ (hg ⟨z, hz⟩ z (hU ⟨z, hz⟩)))
      refine congrArg _ (funext fun i ↦ ?_)
      rw [← ht i ⟨z, hz⟩, 𝓡.germ_res_apply]
    refine ⟨t, eq, fun t' eq' ↦ funext fun i ↦ ?_⟩
    refine TopCat.Presheaf.section_ext ⟨𝓡, h𝓡⟩ _ _ _ fun z hz ↦ ?_
    exact congrFun ((h ⟨z, le hz⟩).injective (a₁ := fun i ↦ 𝓡.germ W z hz (t' i))
      (a₂ := fun i ↦ 𝓡.germ W z hz (t i)) ((modules_germ_comb le e t' z hz).symm.trans
        ((congrArg _ (eq'.trans eq.symm)).trans (modules_germ_comb le e t z hz)))) i
  · intro h x
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
      obtain ⟨U₁, hU₁, lift⟩ := exists_sections_germ_eq 𝓡 v
      have hx : (x : X) ∈ V ⊓ U₁ := ⟨x.2, hU₁⟩
      have le₁ : V ⊓ U₁ ≤ V := inf_le_left
      obtain ⟨g, hg⟩ := lift (V ⊓ U₁) hx inf_le_right
      obtain ⟨U₂, hU₂, eq⟩ := exists_forall_germ_eq 𝓜.presheaf hx
        (s := fun _ : Unit ↦ modules_comb le₁ e g) (t := fun _ ↦ 0) fun _ ↦
          (modules_germ_comb le₁ e g x hx).trans
            ((congrArg _ (funext hg)).trans (hv.trans (map_zero _).symm))
      -- The coefficients `g` are zero over a smaller neighborhood, since those of `0` are unique.
      have le₂ : V ⊓ U₁ ⊓ U₂ ≤ V ⊓ U₁ := inf_le_left
      have zero := (h _ (le₂.trans le₁) (modules_comb (le₂.trans le₁) e 0)).unique
        (y₁ := fun i ↦ 𝓡.map (homOfLE le₂).op (g i)) (y₂ := 0) (by
          refine TopCat.Presheaf.section_ext ⟨𝓜.presheaf, h𝓜⟩ _ _ _ fun z hz ↦ ?_
          refine (modules_germ_comb (le₂.trans le₁) e _ z hz).trans (Eq.trans ?_
            (modules_germ_comb (le₂.trans le₁) e 0 z hz).symm)
          refine (congrArg _ (funext fun i ↦ 𝓡.germ_res_apply (homOfLE le₂) z hz (g i))).trans ?_
          refine (modules_germ_comb le₁ e g z hz.1).symm.trans ((eq z hz.1 hz.2 ()).trans ?_)
          refine (map_zero _).trans (Eq.trans (map_zero _).symm (congrArg _ (funext fun i ↦ ?_)))
          exact (map_zero _).symm) rfl
      refine funext fun i ↦ (hg i).symm.trans ?_
      refine (𝓡.germ_res_apply (homOfLE le₂) x ⟨hx, hU₂⟩ (g i)).symm.trans ?_
      exact (congrArg _ (congrFun zero i)).trans (map_zero _)
    · intro y
      obtain ⟨W, le, hW, s, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq 𝓜.presheaf y x.2
      obtain ⟨g, hg, -⟩ := h W le s
      exact ⟨_, (modules_germ_comb le e g x hW).symm.trans (congrArg _ hg)⟩

end Resolution
