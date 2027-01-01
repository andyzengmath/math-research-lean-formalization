module

public import HolFol.MappingPath

/-!
# Homotopy inverses of weak equivalences

Let `A` be a commutative algebra over a field `k` of characteristic zero. We consider connective
`L∞`-algebroids over `A`, that is, `L∞`-algebroids in negative degrees of the shifted grading, and
the `L∞`-morphisms between them.

* A **weak equivalence** is an `L∞`-morphism whose first Taylor coefficient is a quasi-isomorphism
  (`HolFol.LInfAlgebroidCat.IsWeakEquiv`).
* A **homotopy** between two `L∞`-morphisms from `X` to `Y` is an edge of the mapping space from `X`
  to `Y`. This is an `L∞`-morphism `Ω ⊗ X → Ω ⊗ Y` over `Ω ⊗ A`, where `Ω` is the algebra of
  polynomial forms on the interval, with the two given values at the end points
  (`HolFol.LInfAlgebroidCat.nonempty_edge_iff`). The homotopies correspond to the `L∞`-morphisms
  over `A` from `X` to the paths in `Y` with constant anchor
  (`HolFol.LInfAlgebroidCat.nonempty_edge_iff_paths`). Two `L∞`-morphisms are **homotopic** if they
  are joined by a finite chain of homotopies (`HolFol.LInfAlgebroidCat.Homotopic`).
* Two connective `L∞`-algebroids are **weakly equivalent** if they are joined by a zigzag of weak
  equivalences between connective `L∞`-algebroids (`HolFol.LInfAlgebroidCat.WeaklyEquivalent`).

The main theorems are the following. The source `T` in the first theorem and the `L∞`-algebroids `X`
and `Y` in the other theorems have projective modules. The modules need not be finitely generated.

* `HolFol.LInfAlgebroidCat.exists_comp_edge`: for a weak equivalence `F : X → Y` and an
  `L∞`-morphism `u : T → Y` there are an `L∞`-morphism `G : T → X` and a homotopy from `F ∘ G` to
  `u`. Here the modules of `X` and `Y` are arbitrary. It is enough that `Y` is connective, that `X`
  has no higher anchors and that the degrees of `T` are bounded above.
* `HolFol.LInfAlgebroidCat.IsWeakEquiv.exists_homotopyInverse`: every weak equivalence `F : X → Y`
  has a homotopy inverse. This is a weak equivalence `G : Y → X` such that `F ∘ G` and `G ∘ F` are
  homotopic to the identities.
* `HolFol.LInfAlgebroidCat.isWeakEquiv_of_homotopic`: every homotopy equivalence is a weak
  equivalence. This holds for all `L∞`-algebroids over a graded-commutative dg algebra.
* `HolFol.LInfAlgebroidCat.isWeakEquiv_iff_exists_homotopyInverse`: the weak equivalences between
  `X` and `Y` are the homotopy equivalences.
* `HolFol.LInfAlgebroidCat.WeaklyEquivalent.exists_homotopyEquiv`: if `X` and `Y` are weakly
  equivalent, then there are weak equivalences in both directions whose compositions are homotopic
  to the identities. The modules of the `L∞`-algebroids in the zigzag are arbitrary. For example,
  the augmentation of a resolution `X` of a module `𝔣` of derivations is a weak equivalence from `X`
  to `𝔣` (`HolFol.LInfAlgebroidCat.isWeakEquiv_augmentation`), and `𝔣` need not be projective. So
  any two resolutions of `𝔣` are homotopy equivalent
  (`HolFol.LInfAlgebroidCat.IsResolution.exists_homotopyEquiv`).

The theorem on homotopy inverses in the paper on global `L∞`-algebroid resolutions consists of the
second and the last of these theorems for modules which are finitely generated in every degree. The
formulations there are different in two points.

* The homotopies are the pointed polynomial cylinders. These are homotopies of the
  Chevalley–Eilenberg algebras over the polynomial forms on the interval. An edge of the mapping
  space gives a pointed polynomial cylinder between the pull-backs of cochains
  (`HolFol.LInfAlgebroidCat.pointedPolynomialHomotopic_cePull`). It is pointed because an
  `L∞`-morphism over the forms satisfies `F 1 = 0`. If `X` and `Y` are finitely generated in each
  degree and `Y` is projective, then the edges are the same as the pointed polynomial cylinders of
  the paper, by `HolFol.LInfAlgebroidCat.nonempty_edge_iff_joinedByCylinder`. The theorems in terms
  of these cylinders are in `HolFol.PointedCylinders`.
* The hypothesis of the last theorem is that `X` and `Y` are equivalent in the localization of the
  category of connective `L∞`-algebroids and strict morphisms at the quasi-isomorphisms. A zigzag of
  weak equivalences gives such an equivalence, because the mapping path object and its connective
  cover replace a weak equivalence by two strict quasi-isomorphisms. The converse uses the
  description of the mapping spaces of the localization by the polynomial mapping spaces. Both facts
  are proved in `HolFol.StrictLocalization` for the ordinary localization
  (`HolFol.nonempty_iso_strictLocalization_iff`), and
  `HolFol.exists_homotopyEquiv_of_iso_strictLocalization` is the theorem for this localization. One
  homotopy is enough for each composition (`HolFol.LInfAlgebroidCat.homotopic_iff_nonempty_edge`).

For the first theorem let `P` be the mapping path object of `F`, with the strict morphisms
`π : P → X` and `p : P → Y` (`HolFol.LInfAlgebroidCat.exists_mappingPath`). Since `p` is surjective
with an acyclic kernel and `T` has projective modules, there is an `L∞`-morphism `S : T → P` with
`p ∘ S = u`. Let `G = π ∘ S`. The composition of `S` with the `L∞`-morphism from `P` to the paths in
`Y` starts at `F ∘ π ∘ S = F ∘ G` and ends at `p ∘ S = u`.
-/

@[expose] public section

universe u

namespace HolFol

open CategoryTheory DirectSum GSym TensorProduct SimplicialCategory

/-! ### Chain homotopies and quasi-isomorphisms -/

section QuasiIso

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W]
variable {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A W']
variable {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'}

/-- A chain map which is chain homotopic to a quasi-isomorphism is a quasi-isomorphism. -/
theorem IsQuasiIso.of_homotopy {f g : W →ₗ[k] W'} (hf : IsQuasiIso 𝓦 𝓦' f)
    (hg : ∀ i, ∀ x ∈ 𝓦.gr i, g x ∈ 𝓦'.gr i) (hgd : ∀ x, g (𝓦.d x) = 𝓦'.d (g x))
    {H : W →ₗ[k] W'} (hH : IsHomog 𝓦.gr 𝓦'.gr (-1) H)
    (hHd : ∀ x, 𝓦'.d (H x) + H (𝓦.d x) = g x - f x) : IsQuasiIso 𝓦 𝓦' g := by
  have key {i x} (hx : x ∈ 𝓦.gr i) (hdx : 𝓦.d x = 0) :
      ∃ y ∈ 𝓦'.gr (i - 1), g x = f x + 𝓦'.d y := by
    have h := hHd x
    rw [hdx, map_zero, add_zero] at h
    exact ⟨H x, sub_eq_add_neg i 1 ▸ hH i x hx, by rw [h, add_sub_cancel]⟩
  refine ⟨hg, hgd, fun i x hx hdx y' hy' hxy ↦ ?_, fun i x' hx' hdx' ↦ ?_⟩
  · obtain ⟨y, hy, hgf⟩ := key hx hdx
    exact hf.injective i x hx hdx (y' - y) (sub_mem hy' hy) (by
      rw [map_sub, ← hxy, hgf, add_sub_cancel_right])
  · obtain ⟨x, hx, hdx, y', hy', rfl⟩ := hf.surjective i x' hx' hdx'
    obtain ⟨y, hy, hgf⟩ := key hx hdx
    exact ⟨x, hx, hdx, y' - y, sub_mem hy' hy, by rw [hgf, map_sub]; abel⟩

/-- Let `f` and `g` be chain maps in opposite directions. If `g ∘ f` and `f ∘ g` are
quasi-isomorphisms, then `f` is a quasi-isomorphism. -/
theorem IsQuasiIso.of_comp_of_comp {f : W →ₗ[k] W'} {g : W' →ₗ[k] W}
    (hf : ∀ i, ∀ x ∈ 𝓦.gr i, f x ∈ 𝓦'.gr i) (hfd : ∀ x, f (𝓦.d x) = 𝓦'.d (f x))
    (hg : ∀ i, ∀ x ∈ 𝓦'.gr i, g x ∈ 𝓦.gr i) (hgd : ∀ x, g (𝓦'.d x) = 𝓦.d (g x))
    (hgf : IsQuasiIso 𝓦 𝓦 (g ∘ₗ f)) (hfg : IsQuasiIso 𝓦' 𝓦' (f ∘ₗ g)) :
    IsQuasiIso 𝓦 𝓦' f := by
  refine ⟨hf, hfd, fun i x hx hdx y' hy' hxy ↦ ?_, fun i x' hx' hdx' ↦ ?_⟩
  · exact hgf.injective i x hx hdx (g y') (hg _ _ hy') ((congrArg g hxy).trans (hgd y'))
  · obtain ⟨x, hx, hdx, y', hy', h⟩ := hfg.surjective i x' hx' hdx'
    exact ⟨g x, hg i x hx, by rw [← hgd, hdx, map_zero], y', hy', h⟩

end QuasiIso

namespace LInfAlgebroidCat

section WeakEquiv

variable {k A : Type u} [Field k] [CharZero k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
  {X Y Z : LInfAlgebroidCat 𝓐}

/-! ### Weak equivalences -/

/-- An `L∞`-morphism is a **weak equivalence** if its first Taylor coefficient is a
quasi-isomorphism. -/
def IsWeakEquiv (F : X ⟶ Y) : Prop := IsQuasiIso X.dg Y.dg (F.F ∘ₗ ι X.dg.gr)

/-- The first Taylor coefficient of a composition is the composition of the first Taylor
coefficients. -/
theorem comp_F_ι (F : X ⟶ Y) (G : Y ⟶ Z) :
    (F ≫ G).F ∘ₗ ι X.dg.gr = (G.F ∘ₗ ι Y.dg.gr) ∘ₗ F.F ∘ₗ ι X.dg.gr :=
  LinearMap.ext fun x ↦ congrArg G.F (expo_ι F.isHomog_F F.F_one x)

/-- The first Taylor coefficient of the identity is the identity. -/
theorem id_F_ι (X : LInfAlgebroidCat 𝓐) : LInfHom.F (𝟙 X) ∘ₗ ι X.dg.gr = .id :=
  LinearMap.ext fun x ↦ letter_ι x

/-- The identity is a weak equivalence. -/
theorem isWeakEquiv_id (X : LInfAlgebroidCat 𝓐) : IsWeakEquiv (𝟙 X) := by
  rw [IsWeakEquiv, id_F_ι]
  exact ⟨fun _ _ hx ↦ hx, fun _ ↦ rfl, fun i x _ _ y hy h ↦ ⟨y, hy, h.symm⟩,
    fun i x hx hdx ↦ ⟨x, hx, hdx, 0, zero_mem _, by rw [map_zero, add_zero]; rfl⟩⟩

/-- A strict morphism which is a quasi-isomorphism is a weak equivalence. -/
theorem isWeakEquiv_toLInfHom {p : X.carrier →ₗ[A] Y.carrier}
    (hp : IsStrictHom X.str.toPreLInfAlgebroid Y.str.toPreLInfAlgebroid p)
    (h : IsQuasiIso X.dg Y.dg (p.restrictScalars k)) : IsWeakEquiv (hp.toLInfHom : X ⟶ Y) :=
  (congrArg (IsQuasiIso X.dg Y.dg) (LinearMap.ext fun x ↦ congrArg p (letter_ι x))).mpr h

/-- The composition of two weak equivalences is a weak equivalence. -/
theorem IsWeakEquiv.comp {F : X ⟶ Y} {G : Y ⟶ Z} (hF : IsWeakEquiv F) (hG : IsWeakEquiv G) :
    IsWeakEquiv (F ≫ G) := by
  rw [IsWeakEquiv, comp_F_ι]
  exact IsQuasiIso.comp hG hF

/-- If `G ∘ F` and `G` are weak equivalences, then so is `F`. -/
theorem IsWeakEquiv.of_comp {F : X ⟶ Y} {G : Y ⟶ Z} (h : IsWeakEquiv (F ≫ G))
    (hG : IsWeakEquiv G) : IsWeakEquiv F := by
  rw [IsWeakEquiv, comp_F_ι] at h
  exact h.of_comp hG F.linearPart_mem (F.map_d_letter X.str_ι Y.str_ι) fun _ ↦ rfl

/-! ### Homotopic morphisms -/

/-- Two `L∞`-morphisms from `X` to `Y` are **homotopic** if they are joined by a finite chain of
edges of the mapping space from `X` to `Y`, where every edge can have either direction. An edge from
`F` to `G` is an `L∞`-morphism over the polynomial forms on the interval with the value `F` at the
vertex `0` and the value `G` at the vertex `1` (`HolFol.LInfAlgebroidCat.nonempty_edge_iff`). -/
def Homotopic (F G : X ⟶ Y) : Prop :=
  Relation.EqvGen (fun F G : X ⟶ Y ↦
    Nonempty (SSet.Edge (homEquiv' X Y F) (homEquiv' X Y G))) F G

namespace Homotopic

variable {F G H : X ⟶ Y}

/-- The end points of an edge are homotopic. -/
theorem of_edge (h : Nonempty (SSet.Edge (homEquiv' X Y F) (homEquiv' X Y G))) :
    Homotopic F G := Relation.EqvGen.rel _ _ h

theorem refl (F : X ⟶ Y) : Homotopic F F := Relation.EqvGen.refl _

theorem symm (h : Homotopic F G) : Homotopic G F := Relation.EqvGen.symm _ _ h

theorem trans (h : Homotopic F G) (h' : Homotopic G H) : Homotopic F H :=
  Relation.EqvGen.trans _ _ _ h h'

/-- The compositions of homotopic morphisms with a morphism `K` from their target are homotopic. -/
theorem comp_right (h : Homotopic F G) (K : Y ⟶ Z) : Homotopic (F ≫ K) (G ≫ K) := by
  induction h with
  | rel F G h => exact of_edge (nonempty_edge_comp_right h K)
  | refl F => exact refl _
  | symm F G _ h => exact h.symm
  | trans F G H _ _ h h' => exact h.trans h'

/-- The compositions of homotopic morphisms with a morphism `K` to their source are homotopic. -/
theorem comp_left (K : Z ⟶ X) (h : Homotopic F G) : Homotopic (K ≫ F) (K ≫ G) := by
  induction h with
  | rel F G h => exact of_edge (nonempty_edge_comp_left K h)
  | refl F => exact refl _
  | symm F G _ h => exact h.symm
  | trans F G H _ _ h h' => exact h.trans h'

end Homotopic

/-- **An edge gives a chain homotopy.** Suppose that the mapping space from `X` to `Y` has an edge
from `F` to `G`. Then the first Taylor coefficients of `F` and `G` are chain homotopic by a homotopy
`H` of degree `-1` which is linear over `𝓐` up to the sign of a map of degree `-1`. In the proof `H`
is the integral over the interval of the first Taylor coefficient of the edge. -/
theorem exists_chainHomotopy_of_edge {F G : X ⟶ Y}
    (h : Nonempty (SSet.Edge (homEquiv' X Y F) (homEquiv' X Y G))) :
    ∃ H : X.carrier →ₗ[k] Y.carrier, IsHomog X.dg.gr Y.dg.gr (-1) H ∧
      (∀ i, ∀ a ∈ 𝓐.gr i, ∀ x, H (a • x) = i.negOnePow • a • H x) ∧
      ∀ x, Y.dg.d (H x) + H (X.dg.d x) = G.F (ι X.dg.gr x) - F.F (ι X.dg.gr x) := by
  obtain ⟨K, rfl, rfl⟩ := nonempty_edge_iff.1 h
  obtain ⟨r, hr, -, -, hrd'⟩ := exists_formHomotopy k 1 0
  have hrd (y) : (Y.dg.tensor (formCdga k 1)).d (hmap (𝓑 := formCdga k 1) Y.dg.toGrModule r y) +
      hmap Y.dg.toGrModule r ((Y.dg.tensor (formCdga k 1)).d y) =
        y - tmk (formCdga k 1) Y.dg.toGrModule 1
          (evalAt (formVertex k 1 0) Y.dg.toGrModule y) := by
    refine (hmap_d_add (φ := .id (formCdga k 1)) (ψ := formMap k fun _ ↦ 0) Y.dg hr hrd' y).trans ?_
    rw [bmap_id, bmap_formMap_const]
  -- the first Taylor coefficient of the edge on the constant families
  let K₁ (x : X.carrier) : TMod (formCdga k 1) Y.dg.toGrModule :=
    K.F (ι _ (tmk (formCdga k 1) X.dg.toGrModule 1 x))
  have hK₁ (i) (x) : (K.eval (formVertex k 1 i)).F (ι X.dg.gr x) =
      evalAt (formVertex k 1 i) Y.dg.toGrModule (K₁ x) := by
    rw [LInfHom.eval_F, ParamExt.incS_ι]
  have hdK₁ (x) : (Y.dg.tensor (formCdga k 1)).d (K₁ x) = K₁ (X.dg.d x) := by
    refine (K.map_d_letter (X.str.tensor_spec _ X.str_ι).1 (Y.str.tensor_spec _ Y.str_ι).1
      _).symm.trans ?_
    rw [tensor_d_tmk_one]
    rfl
  have hK₁a (a : A) (x) : K₁ (a • x) = tm (formCdga k 1) 𝓐 1 a • K₁ x := by
    have e := K.isLin_F.map_smul_mul (tm (formCdga k 1) 𝓐 1 a)
      (tmk (formCdga k 1) X.dg.toGrModule 1 x) 1
    rw [mul_one, mul_one, ParamExt.one_tm_smul_one_tmk] at e
    exact e
  refine ⟨evalAt (formVertex k 1 1) Y.dg.toGrModule ∘ₗ
    hmap (𝓑 := formCdga k 1) (𝓑' := formCdga k 1) Y.dg.toGrModule r ∘ₗ K.F ∘ₗ ι _ ∘ₗ
      tmk (formCdga k 1) X.dg.toGrModule 1, fun i x hx ↦ ?_, fun i a ha x ↦ ?_, fun x ↦ ?_⟩
  · have h := K.isHomog_F i _ (ι_mem_gr (tmk_one_mem (𝓑 := formCdga k 1) hx))
    rw [add_zero] at h
    exact evalAt_mem _ _ _ _ (isHomog_hmap Y.dg.toGrModule hr i _ h)
  · change evalAt (formVertex k 1 1) Y.dg.toGrModule (hmap (𝓑' := formCdga k 1) _ r (K₁ (a • x))) =
      i.negOnePow • a •
        evalAt (formVertex k 1 1) Y.dg.toGrModule (hmap (𝓑' := formCdga k 1) _ r (K₁ x))
    rw [hK₁a, hmap_smul _ hr ha, map_units_smul, evalAt_smul, evalHom_tm_one, neg_one_mul,
      Int.negOnePow_neg]
  · have e := congrArg (evalAt (formVertex k 1 1) Y.dg.toGrModule) (hrd (K₁ x))
    rw [map_add, map_sub, evalAt_tmk_one, hdK₁] at e
    rw [hK₁, hK₁, ← e]
    exact congrArg (· + _) (evalAt_d _ Y.dg _).symm

/-- If one of two homotopic morphisms is a weak equivalence, then so is the other one. -/
theorem Homotopic.isWeakEquiv_iff {F G : X ⟶ Y} (h : Homotopic F G) :
    IsWeakEquiv F ↔ IsWeakEquiv G := by
  induction h with
  | rel F G h =>
    obtain ⟨H, hH, -, hd⟩ := exists_chainHomotopy_of_edge h
    refine ⟨fun hF ↦ IsQuasiIso.of_homotopy hF G.linearPart_mem (G.map_d_letter X.str_ι Y.str_ι) hH
      hd, fun hG ↦ IsQuasiIso.of_homotopy hG F.linearPart_mem (F.map_d_letter X.str_ι Y.str_ι)
      (H := -H) (fun i x hx ↦ neg_mem (hH i x hx)) fun x ↦ ?_⟩
    rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, ← neg_add, hd, neg_sub]
    rfl
  | refl F => exact Iff.rfl
  | symm F G _ h => exact h.symm
  | trans F G K _ _ h h' => exact h.trans h'

/-- **Homotopy equivalences are weak equivalences.** If an `L∞`-morphism `F : X → Y` has an
`L∞`-morphism `G : Y → X` such that `F ∘ G` and `G ∘ F` are homotopic to the identities, then `F` is
a weak equivalence. There are no conditions on the degrees and on the modules of `X` and `Y`, and
the algebra can be any graded-commutative dg algebra. -/
theorem isWeakEquiv_of_homotopic {F : X ⟶ Y} {G : Y ⟶ X} (h : Homotopic (G ≫ F) (𝟙 Y))
    (h' : Homotopic (F ≫ G) (𝟙 X)) : IsWeakEquiv F := by
  have h₁ := h.isWeakEquiv_iff.2 (isWeakEquiv_id Y)
  have h₂ := h'.isWeakEquiv_iff.2 (isWeakEquiv_id X)
  rw [IsWeakEquiv, comp_F_ι] at h₁ h₂
  exact IsQuasiIso.of_comp_of_comp F.linearPart_mem (F.map_d_letter X.str_ι Y.str_ι)
    G.linearPart_mem (G.map_d_letter Y.str_ι X.str_ι) h₂ h₁

end WeakEquiv

/-! ### Lifting up to homotopy and homotopy inverses -/

section Connective

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
variable {X Y T : LInfAlgebroidCat (Cdga.ofComm k A)}

/-- **Lifting up to homotopy along a weak equivalence.** Let `X`, `Y` and `T` be `L∞`-algebroids
over a commutative algebra `A` over a field of characteristic zero. Let `Y` be connective, let `X`
have no higher anchors, and let the module of `T` be projective over `A` and zero in all degrees
`i > b`. For example, `X`, `Y` and `T` can be connective. Let `F : X → Y` be a weak equivalence.
Then for every `L∞`-morphism `u : T → Y` there are an `L∞`-morphism `G : T → X` and a homotopy from
`F ∘ G` to `u`, that is, an edge of the mapping space from `T` to `Y`. If `u` is a weak equivalence,
then so is `G`. The modules of `X` and `Y` need not be projective. -/
theorem exists_comp_edge (hX : X.str.StrictAnchor) (hY : Y.IsConnective) {b : ℤ}
    (hT : ∀ i, b < i → T.dg.gr i = ⊥) [Module.Projective A T.carrier] {F : X ⟶ Y}
    (hF : IsWeakEquiv F) (u : T ⟶ Y) :
    ∃ G : T ⟶ X, Nonempty (SSet.Edge (homEquiv' T Y (G ≫ F)) (homEquiv' T Y u)) ∧
      (IsWeakEquiv u → IsWeakEquiv G) := by
  obtain ⟨P, π, p, hπ, hp, Φ, h₀, h₁, ⟨hπ', 𝓝, h𝓝⟩, h⟩ := exists_mappingPath hX hY F
  obtain ⟨hp', 𝓝', h𝓝'⟩ := h hF
  obtain ⟨𝓑, h𝓑⟩ := exists_dualBasis_of_projective T.dg.toGrModule (b := b) hT
  -- the lift `S` of `u` along the end point `p` of the paths
  obtain ⟨S, hS⟩ : ∃ S : T ⟶ P, S ≫ (hp.toLInfHom : P ⟶ Y) = u := by
    obtain ⟨S, hS⟩ := LInfHom.exists_lift (Cdga.isFormAlgebra_ofComm k A).isNonneg 𝓑 ⟨b, h𝓑⟩
      T.str_ι P.str_ι hp hp' h𝓝' u
    exact ⟨S, LInfHom.ext (LinearMap.ext fun c ↦ (LInfHom.toLInfHom_comp_F hp S c).trans (hS c))⟩
  refine ⟨S ≫ (hπ.toLInfHom : P ⟶ X), ?_, fun hu ↦ ?_⟩
  · have e := nonempty_edge_of_paths hY.strictAnchor (S ≫ Φ)
    rwa [Category.assoc, Category.assoc, h₀, h₁, hS, ← Category.assoc] at e
  · have hpw : IsWeakEquiv (hp.toLInfHom : P ⟶ Y) := isWeakEquiv_toLInfHom hp
      (h𝓝'.isQuasiIso hp.map_mem hp' (hp.map_d P.str_ι Y.str_ι))
    have hπw : IsWeakEquiv (hπ.toLInfHom : P ⟶ X) := isWeakEquiv_toLInfHom hπ
      (h𝓝.isQuasiIso hπ.map_mem hπ' (hπ.map_d P.str_ι X.str_ι))
    exact (IsWeakEquiv.of_comp (hS ▸ hu) hpw).comp hπw

/-- **Homotopy inverses of weak equivalences.** Let `X` and `Y` be connective `L∞`-algebroids over a
commutative algebra `A` over a field of characteristic zero whose modules are projective over `A`.
Then every weak equivalence `F : X → Y` has a homotopy inverse: there is a weak equivalence
`G : Y → X` such that `F ∘ G` is joined to the identity of `Y` and `G ∘ F` is joined to the identity
of `X` by finite chains of homotopies. The homotopies are the edges of the mapping spaces, that is,
the `L∞`-morphisms over the polynomial forms on the interval. -/
theorem IsWeakEquiv.exists_homotopyInverse (hX : X.IsConnective) (hY : Y.IsConnective)
    [Module.Projective A X.carrier] [Module.Projective A Y.carrier] {F : X ⟶ Y}
    (hF : IsWeakEquiv F) :
    ∃ G : Y ⟶ X, IsWeakEquiv G ∧ Homotopic (G ≫ F) (𝟙 Y) ∧ Homotopic (F ≫ G) (𝟙 X) := by
  -- `G` is a right inverse of `F` up to homotopy, and `F'` is a right inverse of `G`
  obtain ⟨G, hGF, hG⟩ := exists_comp_edge hX.strictAnchor hY hY.gr_eq_bot hF (𝟙 Y)
  replace hGF := Homotopic.of_edge hGF
  replace hG := hG (isWeakEquiv_id Y)
  obtain ⟨F', hF', -⟩ := exists_comp_edge hY.strictAnchor hX hX.gr_eq_bot hG (𝟙 X)
  replace hF' := Homotopic.of_edge hF'
  refine ⟨G, hG, hGF, ?_⟩
  have h₁ : Homotopic (F ≫ G) ((F' ≫ G) ≫ F ≫ G) := by
    have h := hF'.symm.comp_right (F ≫ G)
    rwa [Category.id_comp] at h
  have h₂ : Homotopic ((F' ≫ G) ≫ F ≫ G) (F' ≫ G) := by
    have h := (hGF.comp_right G).comp_left F'
    rwa [Category.id_comp, Category.assoc, ← Category.assoc F' G] at h
  exact h₁.trans (h₂.trans hF')

/-- **Weak equivalences and homotopy equivalences.** Let `X` and `Y` be connective `L∞`-algebroids
over a commutative algebra `A` over a field of characteristic zero whose modules are projective over
`A`. Then an `L∞`-morphism `F : X → Y` is a weak equivalence if and only if there is an
`L∞`-morphism `G : Y → X` such that `F ∘ G` and `G ∘ F` are joined to the identities by finite
chains of homotopies. -/
theorem isWeakEquiv_iff_exists_homotopyInverse (hX : X.IsConnective) (hY : Y.IsConnective)
    [Module.Projective A X.carrier] [Module.Projective A Y.carrier] {F : X ⟶ Y} :
    IsWeakEquiv F ↔ ∃ G : Y ⟶ X, Homotopic (G ≫ F) (𝟙 Y) ∧ Homotopic (F ≫ G) (𝟙 X) :=
  ⟨fun hF ↦ let ⟨G, _, h⟩ := hF.exists_homotopyInverse hX hY; ⟨G, h⟩,
    fun ⟨_, h, h'⟩ ↦ isWeakEquiv_of_homotopic h h'⟩

/-! ### Zigzags of weak equivalences -/

/-- Two connective `L∞`-algebroids over `A` are **weakly equivalent** if they are joined by a finite
zigzag of weak equivalences between connective `L∞`-algebroids over `A`. This is the equivalence
relation generated by the pairs `(Z, Z')` for which there is a weak equivalence from `Z` to `Z'`.
The modules of the `L∞`-algebroids in the zigzag need not be projective. -/
def WeaklyEquivalent : {Z : LInfAlgebroidCat (Cdga.ofComm k A) // Z.IsConnective} →
    {Z : LInfAlgebroidCat (Cdga.ofComm k A) // Z.IsConnective} → Prop :=
  Relation.EqvGen fun Z Z' ↦ ∃ F : Z.1 ⟶ Z'.1, IsWeakEquiv F

/-- Let `Z` and `Z'` be weakly equivalent, and let `T` be a connective `L∞`-algebroid whose module
is projective. If there is a weak equivalence from `T` to one of `Z` and `Z'`, then there is also a
weak equivalence from `T` to the other one. -/
theorem WeaklyEquivalent.exists_isWeakEquiv_iff
    {Z Z' : {Z : LInfAlgebroidCat (Cdga.ofComm k A) // Z.IsConnective}}
    (h : WeaklyEquivalent Z Z') (hT : T.IsConnective) [Module.Projective A T.carrier] :
    (∃ F : T ⟶ Z.1, IsWeakEquiv F) ↔ ∃ F : T ⟶ Z'.1, IsWeakEquiv F := by
  induction h with
  | rel Z Z' h =>
    obtain ⟨K, hK⟩ := h
    refine ⟨fun ⟨F, hF⟩ ↦ ⟨F ≫ K, hF.comp hK⟩, fun ⟨F, hF⟩ ↦ ?_⟩
    obtain ⟨G, -, hG⟩ := exists_comp_edge Z.2.strictAnchor Z'.2 hT.gr_eq_bot hK F
    exact ⟨G, hG hF⟩
  | refl Z => exact Iff.rfl
  | symm Z Z' _ h => exact h.symm
  | trans Z Z' Z'' _ _ h h' => exact h.trans h'

/-- **Weakly equivalent `L∞`-algebroids on projective modules are homotopy equivalent.** Let `X` and
`Y` be connective `L∞`-algebroids over a commutative algebra `A` over a field of characteristic zero
whose modules are projective over `A`. Suppose that `X` and `Y` are joined by a finite zigzag of
weak equivalences between connective `L∞`-algebroids over `A`, whose modules need not be projective.
Then there are weak equivalences `F : X → Y` and `G : Y → X` in both directions such that `F ∘ G` is
joined to the identity of `Y` and `G ∘ F` is joined to the identity of `X` by finite chains of
homotopies. The homotopies are the edges of the mapping spaces, that is, the `L∞`-morphisms over the
polynomial forms on the interval. By `HolFol.LInfAlgebroidCat.IsWeakEquiv.exists_homotopyInverse`
every weak equivalence from `X` to `Y` can be taken as `F`. -/
theorem WeaklyEquivalent.exists_homotopyEquiv {hX : X.IsConnective} {hY : Y.IsConnective}
    [Module.Projective A X.carrier] [Module.Projective A Y.carrier]
    (h : WeaklyEquivalent ⟨X, hX⟩ ⟨Y, hY⟩) :
    ∃ (F : X ⟶ Y) (G : Y ⟶ X), IsWeakEquiv F ∧ IsWeakEquiv G ∧
      Homotopic (G ≫ F) (𝟙 Y) ∧ Homotopic (F ≫ G) (𝟙 X) := by
  obtain ⟨F, hF⟩ := (h.exists_isWeakEquiv_iff hX).1 ⟨𝟙 X, isWeakEquiv_id X⟩
  obtain ⟨G, hG, h₁, h₂⟩ := hF.exists_homotopyInverse hX hY
  exact ⟨F, G, hF, hG, h₁, h₂⟩

/-! ### Resolutions of a module of derivations -/

variable {𝔣 : Submodule A (Derivation k A A)}

/-- **The augmentation of a resolution is a weak equivalence.** Let `X` be a resolution of the
module `𝔣` of derivations, which is closed under the bracket. Then the anchor is a weak equivalence
from `X` to the Lie–Rinehart algebra `𝔣`. The module `𝔣` need not be projective. -/
theorem isWeakEquiv_augmentation (h : X.IsResolution 𝔣) : IsWeakEquiv h.augmentation := by
  have hp := h.strictAnchor.isStrictHom_anchor h.lie_mem h.anchor_mem
  have ker (x : X.carrier) : X.str.anchor.codRestrict 𝔣 h.anchor_mem x = 0 ↔ X.str.anchor x = 0 :=
    Subtype.ext_iff
  obtain ⟨𝓝, h𝓝⟩ := exists_isAcyclicKernel X.dg (p := X.str.anchor.codRestrict 𝔣 h.anchor_mem)
    (fun x ↦ (ker _).2 (by rw [← X.str_ι, h.strictAnchor.anchor_q_ι]))
    fun m x hx px dx ↦ by
      obtain ⟨y, hy, ρy, dy⟩ := X.dg.exists_homogeneous_primitive h.gr_eq_bot
        (fun i hi x hx ↦ X.str.anchor_eq_zero_of_ne hi hx) h.exact m x hx ((ker x).1 px) dx
      exact ⟨y, hy, (ker y).2 ρy, dy⟩
  exact isWeakEquiv_toLInfHom hp (h𝓝.isQuasiIso hp.map_mem (fun ⟨D, hD⟩ ↦ by
    rw [← h.range_anchor] at hD
    obtain ⟨x, hx⟩ := hD
    exact ⟨x, Subtype.ext hx⟩)
    (hp.map_d X.str_ι (LInfAlgebroid.ofDerivations_q_ι 𝔣 h.lie_mem)))

/-- **Resolutions are homotopy equivalent.** For two resolutions `X` and `Y` of the same module `𝔣`
of derivations there are weak equivalences `F : X → Y` and `G : Y → X` such that `F ∘ G` and `G ∘ F`
are joined to the identities by finite chains of homotopies. This is the theorem on weakly
equivalent `L∞`-algebroids for the zigzag `X → 𝔣 ← Y` of the two augmentations. -/
theorem IsResolution.exists_homotopyEquiv (hX : X.IsResolution 𝔣) (hY : Y.IsResolution 𝔣) :
    ∃ (F : X ⟶ Y) (G : Y ⟶ X), IsWeakEquiv F ∧ IsWeakEquiv G ∧
      Homotopic (G ≫ F) (𝟙 Y) ∧ Homotopic (F ≫ G) (𝟙 X) :=
  have := hX.projective
  have := hY.projective
  have h𝔣 : (LInfAlgebroidCat.ofDerivations 𝔣 hX.lie_mem).IsConnective := fun i hi ↦
    (Submodule.eq_bot_iff _).2 fun _ hD ↦
      (DGModule.mem_ofDerivations_gr.1 hD).resolve_left (by lia)
  WeaklyEquivalent.exists_homotopyEquiv (hX := hX.gr_eq_bot) (hY := hY.gr_eq_bot)
    (.trans _ ⟨_, h𝔣⟩ _ (.rel _ _ ⟨_, isWeakEquiv_augmentation hX⟩)
      (.symm _ _ (.rel _ _ ⟨_, isWeakEquiv_augmentation hY⟩)))

end Connective

end LInfAlgebroidCat

end HolFol
