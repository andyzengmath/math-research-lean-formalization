module

public import GlobalResolutions.BundlePrism
public import GlobalResolutions.Representations

/-!
# Homotopy invariance of representations up to homotopy

Let `f : X → Y` and `g : Y → X` be morphisms of smooth simplicial sets over `M`, and let `H` be a
homotopy from `f ∘ g` to the identity of `Y` and `K` a homotopy from `g ∘ f` to the identity of `X`.
It is assumed that `H` and `K` preserve the smooth families of simplices, and that they are constant
on the vertices. Then the pull-back `f^*` is a quasi-equivalence from the dg category of
representations up to homotopy of `Y` to that of `X` (Theorem 8.3). More precisely, `f^*` is a chain
homotopy equivalence on all complexes of morphisms, and each representation `P` of `X` is isomorphic
to `f^* (g^* P)` by a closed isomorphism of degree zero. No compatibility of `H` and `K` is assumed,
and no filling condition on `X` or `Y`.

The proof uses gauges, as in the paper. In this paragraph `f` and `g` are two morphisms from `S` to
`T`. Let `P_h` be the prism operator of a homotopy `h` from `f` to `g` which is constant on the
vertices. For a representation `A` of `T` with the cochain `r_A`, the gauge
`U_A = P_h r_A` has the total degree zero. It is the identity on vertices, because `r_A` is the
identity on constant edges. Hence it is invertible (Lemma 8.2), and the inverse is a finite
geometric series, because a cochain of total degree zero which vanishes on vertices lowers the
internal degree. The Maurer–Cartan equation gives `D U_A = 0`, so that `U_A` is a closed isomorphism
from `g^* A` to `f^* A`. For a cochain `α` with values in the linear maps from the bundle of `A` to
the bundle of `B` one has `D P_h α + P_h D α = U_B ⋆ g^* α - f^* α ⋆ U_A`. Thus the gauges and the
prism operator form a homotopy of dg functors from `g^*` to `f^*`, and the general criterion for
quasi-equivalences applies.

The pull-back does not change the graded bundle and the internal differential. If the vertices of
`X` and of `Y` are the points of `M`, then the internal differential is a family of endomorphisms of
the fibres over `M`, and the theorem restricts to the full subcategories which are given by a
condition on the graded bundle with its internal differential.

## Main definitions

* `BundleCochain.inverse`: the geometric series.
* `Rep.gauge`, `Rep.gaugeIso`: the gauge as a cochain and as a closed isomorphism.
* `Rep.pullbackHomotopy`: the homotopy of dg functors which belongs to a homotopy of maps.
* `Rep.pullbackPullbackIso`: the closed isomorphism from `P` to `f^* (g^* P)`.
* `Rep.internalDifferential`: the internal differential as a family over `M`.
* `Rep.HasProperty`: a condition on the graded bundle with its internal differential.

## Main results

* `Rep.D_prism`: the homotopy formula.
* `Rep.homotopyEquivalences_pullback`: `f^*` is a chain homotopy equivalence on the complexes of
  morphisms.
* `Rep.exists_closed_isomorphism`: every representation of `X` is isomorphic to a pull-back from
  `Y`, by a closed isomorphism of degree zero.
* `Rep.isQuasiEquivalence_pullback`: `f^*` is a quasi-equivalence.
* `Rep.bijective_base`: if the vertices of `X` are the points of `M`, then so are those of `Y`.
* `Rep.isQuasiEquivalence_pullback_restrict`: the theorem for full subcategories.
-/

@[expose] public section

open CategoryTheory HomologicalComplex
open scoped Simplicial

noncomputable section

namespace GlobalResolutions

universe u v

open GradedBundle SmoothSimplicialSet BundleCochain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace BundleCochain

variable {S : SmoothSimplicialSet.{u} I M} {V : GradedBundle.{v} I M}

/-- The powers `u ⋆ ⋯ ⋆ u` of a cochain `u` with values in the endomorphisms of `V`. -/
def convPow (u : BundleCochain S V V) : ℕ → BundleCochain S V V
  | 0 => 1
  | i + 1 => convPow u i ⋆ u

/-- The geometric series `∑_{i ≤ w} (1 - u)^{⋆ i}`. The bound `w` is the largest difference of the
degrees of two bundles of `V` of positive rank, and `0` if there are none. The series is the inverse
of `u` if `u` has the total degree zero and is the identity on the vertices. -/
def inverse (u : BundleCochain S V V) : BundleCochain S V V :=
  ∑ i ∈ Finset.range (Raw.matrixWidth (weight fun _ : Unit => V) + 1), convPow (1 - u) i

private theorem single_one : toMatrix (S := S) (fun _ : Unit => V) () () 1 = 1 := by
  rw [← sum_toMatrix_one S fun _ : Unit => V, Fintype.sum_unique]

private theorem single_convPow (u : BundleCochain S V V) (i : ℕ) :
    toMatrix (fun _ : Unit => V) () () (convPow u i) =
      toMatrix (fun _ : Unit => V) () () u ^ i := by
  induction i with
  | zero => exact single_one.trans (pow_zero _).symm
  | succ i ih =>
    rw [pow_succ, ← ih]
    exact toMatrix_conv (V := fun _ : Unit => V) (a := ()) (b := ()) (c := ()) _ _

private theorem single_inverse (u : BundleCochain S V V) :
    toMatrix (fun _ : Unit => V) () () (inverse u) =
      (Raw.filtration S.space (Matrix (BlockIndex fun _ : Unit => V) (BlockIndex fun _ : Unit => V)
        ℝ)).geometricInverse (toMatrix (fun _ : Unit => V) () () u) := by
  rw [inverse, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [single_convPow, map_sub, single_one]

variable {u : BundleCochain S V V}

/-- The inverse of a smooth normalized cochain of total degree zero is again such a cochain. -/
theorem inverse_mem_morphisms (hu : u ∈ morphisms S V V 0) : inverse u ∈ morphisms S V V 0 := by
  have h := (mem_morphisms_iff_toMatrix (V := fun _ : Unit => V) (a := ()) (b := ())).mp hu
  refine (mem_morphisms_iff_toMatrix (V := fun _ : Unit => V) (a := ()) (b := ())).mpr ?_
  rw [single_inverse]
  refine ⟨(Raw.filtration S.space _).geometricInverse_mem h.1, ?_⟩
  exact AddSubgroup.sum_mem _ fun i _ => (Raw.algebra S.space
    (Matrix (BlockIndex fun _ : Unit => V) (BlockIndex fun _ : Unit => V) ℝ)).pow_mem_zero
      (AddSubgroup.sub_mem _ Raw.one_mem h.2) i

private theorem single_isInverse (hu : u ∈ grade S V V 0)
    (h : ∀ x : S.space _⦋0⦌, u.val 0 x = V.idHom (S.vertex 0 x)) :
    TwistedPrism.Inverse (Raw.algebra S.space
      (Matrix (BlockIndex fun _ : Unit => V) (BlockIndex fun _ : Unit => V) ℝ))
      (toMatrix (fun _ : Unit => V) () () u) (toMatrix (fun _ : Unit => V) () () (inverse u)) := by
  have hu' := (toMatrix_mem_grade_iff (V := fun _ : Unit => V) (a := ()) (b := ())).mpr hu
  rw [single_inverse]
  refine (Raw.filtration S.space _).inverse hu' ⟨AddSubgroup.sub_mem _ hu' Raw.one_mem, ?_⟩
  intro n hn σ
  obtain rfl : n = 0 := by omega
  rw [Raw.Cochain.sub_val, ← single_one (S := S) (V := V), toMatrix_val, toMatrix_val]
  refine sub_eq_zero.mpr (congrArg _ (h σ))

/-- A cochain `u` of total degree zero which is the identity on each vertex is invertible: the
geometric series is a left inverse. -/
theorem inverse_conv (hu : u ∈ grade S V V 0)
    (h : ∀ x : S.space _⦋0⦌, u.val 0 x = V.idHom (S.vertex 0 x)) : inverse u ⋆ u = 1 := by
  apply toMatrix_injective (V := fun _ : Unit => V) (a := ()) (b := ())
  rw [single_one]
  exact (toMatrix_conv (V := fun _ : Unit => V) (a := ()) (b := ()) (c := ()) _ _).trans
    (single_isInverse hu h).left

/-- A cochain `u` of total degree zero which is the identity on each vertex is invertible: the
geometric series is a right inverse. -/
theorem conv_inverse (hu : u ∈ grade S V V 0)
    (h : ∀ x : S.space _⦋0⦌, u.val 0 x = V.idHom (S.vertex 0 x)) : u ⋆ inverse u = 1 := by
  apply toMatrix_injective (V := fun _ : Unit => V) (a := ()) (b := ())
  rw [single_one]
  exact (toMatrix_conv (V := fun _ : Unit => V) (a := ()) (b := ()) (c := ()) _ _).trans
    (single_isInverse hu h).right

end BundleCochain

namespace Rep

section Gauge

variable {S T : SmoothSimplicialSet.{u} I M} {f g : S ⟶ T} (h : PointedHomotopy f g)

/-- The gauge `U_A = P r_A` of a representation `A` of `T` for a pointed homotopy from `f` to `g`.
It is a morphism of degree zero from `g^* A` to `f^* A`. -/
def gauge (A : Rep.{u, v} T) : BundleCochain S A.bundle A.bundle := prism h A.r

variable (A B : Rep.{u, v} T)

/-- The gauge is smooth, normalized and of total degree zero. -/
theorem gauge_mem_morphisms : gauge h A ∈ morphisms S A.bundle A.bundle 0 :=
  mem_morphisms.mpr ⟨A.smooth.prism h, isNormalized_prism h A.unital.higher,
    prism_mem_grade h A.degree⟩

/-- On a vertex `x` the gauge is the value of `r_1` on the constant edge at `f(x)`, which is the
identity. -/
theorem gauge_vertex (x : S.space _⦋0⦌) : (gauge h A).val 0 x = A.bundle.idHom (S.vertex 0 x) := by
  have hx : T.base (f.map.app _ x) = S.vertex 0 x := (f.base_map x).trans (vertex_zero x).symm
  rw [gauge, prism_val, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
    app_congr A.r (h.simplex_vertex x)]
  exact A.unital.edge_app (f.map.app _ x) hx

variable {A B} in
/-- The homotopy formula. For a cochain `α` of total degree `m` with values in the linear maps from
the bundle of `A` to the bundle of `B`, `D(P α) + P(D α) = U_B ⋆ g^* α - f^* α ⋆ U_A`. Here `P α` is
considered as a morphism from `g^* A` to `f^* B`. -/
theorem D_prism {m l : ℤ} (hl : l + 1 = m) {α : BundleCochain T A.bundle B.bundle}
    (hα : α ∈ grade T A.bundle B.bundle m) :
    D (pullback g A) (pullback f B) l (prism h α) + prism h (D A B m α) =
      gauge h B ⋆ BundleCochain.pullback g.map g.base_map α -
        BundleCochain.pullback f.map f.base_map α ⋆ gauge h A := by
  subst hl
  simp only [D_apply, map_sub, map_add, map_neg, map_zsmul, prism_conv h B.degree,
    prism_conv h hα, eq_neg_of_add_eq_zero_left (differential_prism h α), koszul_one,
    koszul_add_one, neg_smul, one_smul, smul_add, smul_neg, smul_smul, koszul_sq, gauge]
  abel

/-- The gauge is closed. -/
theorem D_gauge : D (pullback g A) (pullback f A) 0 (gauge h A) = 0 := by
  have e := differential_prism h A.r
  rw [eq_neg_of_add_eq_zero_left A.maurerCartan, map_neg, prism_conv h A.degree, koszul_one,
    neg_smul, one_smul, neg_add, neg_neg, ← add_assoc, add_right_comm, ← sub_eq_add_neg] at e
  rw [D_apply, koszul_zero, one_smul]
  exact e

/-- The gauge as a closed isomorphism of degree zero from `g^* A` to `f^* A`. The inverse is the
geometric series `∑_i (1 - U)^{⋆ i}`. -/
def gaugeIso : DGCategory.ClosedIso ℝ (pullback g A) (pullback f A) :=
  DGCategory.ClosedIso.ofInverse
    (⟨gauge h A, gauge_mem_morphisms h A⟩ : morphisms S A.bundle A.bundle 0)
    (⟨inverse (gauge h A), inverse_mem_morphisms (gauge_mem_morphisms h A)⟩ :
      morphisms S A.bundle A.bundle 0)
    (Subtype.ext ((homComplex_d_apply (zero_add 1) _).trans (D_gauge h A)))
    (Subtype.ext (inverse_conv (gauge_mem_morphisms h A).2 (gauge_vertex h A)))
    (Subtype.ext (conv_inverse (gauge_mem_morphisms h A).2 (gauge_vertex h A)))

/-- A pointed homotopy from `f` to `g` gives a homotopy from the dg functor `g^*` to the dg functor
`f^*`. It consists of the gauges and of the prism operators. -/
def pullbackHomotopy : (pullbackFunctor g : DGFunctor ℝ (Rep.{u, v} T) (Rep.{u, v} S)).Homotopy
    (pullbackFunctor f) where
  iso := gaugeIso h
  hom A B {m n} hn := (prism h).restrict fun _ hα => by
    have h' := prism_mem_morphisms h hα
    rwa [← hn, add_sub_cancel_right] at h'
  comm A B {l m n} hl hn α := by
    refine Subtype.ext (Eq.trans ?_ (D_prism h hl α.2.2))
    exact congrArg₂ (· + ·) (homComplex_d_apply hl _)
      (congrArg (prism h) (homComplex_d_apply hn α))

end Gauge

section Invariance

variable {X Y : SmoothSimplicialSet.{u} I M} {f : X ⟶ Y} {g : Y ⟶ X}

/-- A pointed homotopy from the composition `g ≫ f` to the identity of `Y` gives a homotopy of dg
functors from the identity to `g^* ∘ f^*`. -/
def homotopyIdComp (h : PointedHomotopy (g ≫ f) (𝟙 Y)) :
    (DGFunctor.id ℝ (Rep.{u, v} Y)).Homotopy ((pullbackFunctor f).comp (pullbackFunctor g)) :=
  pullbackFunctor_comp g f ▸ pullbackFunctor_id (S := Y) ▸ pullbackHomotopy h

/-- For each representation `P` of `X`, a pointed homotopy from `f ≫ g` to the identity of `X` gives
a closed isomorphism of degree zero from `P` to `f^* (g^* P)`. -/
def pullbackPullbackIso (h : PointedHomotopy (f ≫ g) (𝟙 X)) (P : Rep.{u, v} X) :
    DGCategory.ClosedIso ℝ P (pullback f (pullback g P)) :=
  pullback_comp f g P ▸ gaugeIso h P

/-- Theorem 8.3, on objects. Let `f : X → Y` and `g : Y → X` be morphisms with a pointed homotopy
from `f ≫ g` to the identity of `X`. For each representation `P` of `X` there are smooth normalized
cochains `U` and `U'` of total degree zero which are closed isomorphisms, inverse to each other,
between `P` and the pull-back `f^* B` of the representation `B = g^* P` of `Y`. -/
theorem exists_closed_isomorphism (h : PointedHomotopy (f ≫ g) (𝟙 X)) (P : Rep.{u, v} X) :
    ∃ U ∈ morphisms X P.bundle P.bundle 0, ∃ U' ∈ morphisms X P.bundle P.bundle 0,
      D P (pullback f (pullback g P)) 0 U = 0 ∧ D (pullback f (pullback g P)) P 0 U' = 0 ∧
        U' ⋆ U = 1 ∧ U ⋆ U' = 1 := by
  let e := pullbackPullbackIso h P
  exact ⟨e.hom.1, e.hom.2, e.inv.1, e.inv.2,
    (homComplex_d_apply (zero_add 1) e.hom).symm.trans (congrArg Subtype.val e.d_hom),
    (homComplex_d_apply (zero_add 1) e.inv).symm.trans (congrArg Subtype.val e.d_inv),
    congrArg Subtype.val e.inv_comp_hom, congrArg Subtype.val e.hom_comp_inv⟩

variable (h : PointedHomotopy (g ≫ f) (𝟙 Y)) (h' : PointedHomotopy (f ≫ g) (𝟙 X))

include h h' in
/-- Theorem 8.3, on morphisms. Let `f : X → Y` and `g : Y → X` be morphisms of smooth simplicial
sets over `M` with pointed homotopies from `g ≫ f` and from `f ≫ g` to the identities. Then for all
representations `A` and `B` of `Y` the pull-back is a chain homotopy equivalence from the complex of
the morphisms `A → B` to the complex of the morphisms `f^* A → f^* B`. -/
theorem homotopyEquivalences_pullback (A B : Rep.{u, v} Y) :
    homotopyEquivalences (ModuleCat.{max u v} ℝ) (ComplexShape.up ℤ)
      ((pullbackFunctor f).map A B) :=
  DGFunctor.homotopyEquivalences_map _ (pullbackFunctor g) (homotopyIdComp h) (homotopyIdComp h')
    A B

include h h' in
/-- Theorem 8.3. Let `f : X → Y` and `g : Y → X` be morphisms of smooth simplicial sets over `M`
with pointed homotopies from `g ≫ f` and from `f ≫ g` to the identities. Then the pull-back along
`f` is a quasi-equivalence from the dg category of representations up to homotopy of `Y` to that of
`X`. No filling condition on `X` or `Y` is needed. -/
theorem isQuasiEquivalence_pullback :
    (pullbackFunctor f : DGFunctor ℝ (Rep.{u, v} Y) (Rep.{u, v} X)).IsQuasiEquivalence :=
  DGFunctor.isQuasiEquivalence_of_homotopies _ (pullbackFunctor g) (homotopyIdComp h)
    (homotopyIdComp h')

end Invariance

section InternalDifferential

variable {S T : SmoothSimplicialSet.{u} I M}

/-- Let the map from the vertices of `S` to `M` be bijective. Then the internal differential `r_0`
of a representation is a family of endomorphisms of the fibres of its graded bundle, with the points
of `M` as parameters. -/
def internalDifferential (hS : Function.Bijective S.base) (A : Rep.{u, v} S) (y : M) :
    A.bundle.Hom A.bundle y y :=
  A.internal (Function.surjInv hS.2 y) (Function.surjInv_eq hS.2 y)

/-- The internal differential at `y` is the value `r_0(x)` for each vertex `x` over `y`. -/
theorem internalDifferential_eq (hS : Function.Bijective S.base) (A : Rep.{u, v} S)
    (x : S.space _⦋0⦌) {y : M} (h : S.base x = y) :
    A.internalDifferential hS y = A.internal x h :=
  atVertex_congr A.r (hS.1 ((Function.surjInv_eq hS.2 y).trans h.symm))
    (Function.surjInv_eq hS.2 y)

/-- The pull-back of representations does not change the internal differential. -/
theorem internalDifferential_pullback (f : S ⟶ T) (hS : Function.Bijective S.base)
    (hT : Function.Bijective T.base) (A : Rep.{u, v} T) :
    (pullback f A).internalDifferential hS = A.internalDifferential hT := by
  funext y
  exact (pullback_atVertex f.base_map A.r _ (Function.surjInv_eq hS.2 y)).trans
    (internalDifferential_eq hT A _ _).symm

/-- The representations for which the graded bundle with its internal differential has the property
`C`. -/
def HasProperty (C : ∀ V : GradedBundle.{v} I M, (∀ y, V.Hom V y y) → Prop)
    (hS : Function.Bijective S.base) (A : Rep.{u, v} S) : Prop :=
  C A.bundle (A.internalDifferential hS)

/-- The pull-back of a representation with the property `C` has the property `C`, because it has the
same graded bundle and the same internal differential. -/
theorem HasProperty.pullback {C : ∀ V : GradedBundle.{v} I M, (∀ y, V.Hom V y y) → Prop} (f : S ⟶ T)
    (hS : Function.Bijective S.base) (hT : Function.Bijective T.base) {A : Rep.{u, v} T}
    (hA : HasProperty C hT A) : HasProperty C hS (pullback f A) := by
  unfold HasProperty
  rw [internalDifferential_pullback f hS hT]
  exact hA

/-- Let `f : X → Y` and `g : Y → X` be morphisms with pointed homotopies from `g ≫ f` and from
`f ≫ g` to the identities. Then `f` and `g` are inverse to each other on the vertices. So if the
vertices of `X` are the points of `M`, then the same holds for `Y`. -/
theorem bijective_base {X Y : SmoothSimplicialSet.{u} I M} {f : X ⟶ Y} {g : Y ⟶ X}
    (h : PointedHomotopy (g ≫ f) (𝟙 Y)) (h' : PointedHomotopy (f ≫ g) (𝟙 X))
    (hX : Function.Bijective X.base) : Function.Bijective Y.base := by
  have hg : Function.Bijective (g.map.app (Opposite.op ⦋0⦌)) :=
    Function.bijective_iff_has_inverse.mpr ⟨_, h.app_vertex, h'.app_vertex⟩
  have e : Y.base = X.base ∘ g.map.app (Opposite.op ⦋0⦌) := funext fun y => (g.base_map y).symm
  rw [e]
  exact hX.comp hg

/-- Theorem 8.3 for full subcategories. Let the maps from the vertices of `X` and of `Y` to `M` be
bijective, and let `f : X → Y` and `g : Y → X` be morphisms with pointed homotopies from `g ≫ f` and
from `f ≫ g` to the identities. Let `C` be a property of graded bundles with a family of
endomorphisms of the fibres. Then the pull-back along `f` restricts to a quasi-equivalence between
the full subcategories of the representations for which the graded bundle with its internal
differential has the property `C`. One of the two conditions on the vertices follows from the other,
see `bijective_base`. -/
theorem isQuasiEquivalence_pullback_restrict {X Y : SmoothSimplicialSet.{u} I M} {f : X ⟶ Y}
    {g : Y ⟶ X} (h : PointedHomotopy (g ≫ f) (𝟙 Y)) (h' : PointedHomotopy (f ≫ g) (𝟙 X))
    (C : ∀ V : GradedBundle.{v} I M, (∀ y, V.Hom V y y) → Prop)
    (hX : Function.Bijective X.base) (hY : Function.Bijective Y.base) :
    ((pullbackFunctor f).restrict (P := HasProperty.{u, v} C hY) (Q := HasProperty.{u, v} C hX)
      fun _ => HasProperty.pullback f hX hY).IsQuasiEquivalence :=
  DGFunctor.isQuasiEquivalence_restrict (pullbackFunctor f) (pullbackFunctor g) (homotopyIdComp h)
    (homotopyIdComp h') _ fun _ => HasProperty.pullback g hY hX

end InternalDifferential

end Rep

end GlobalResolutions
