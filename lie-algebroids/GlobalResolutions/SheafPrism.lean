module

public import GlobalResolutions.RepresentationInvariance
public import GlobalResolutions.SheafRepresentations

/-!
# The prism operator and the gauges for representations of simplicial presheaves

Let `f`, `g : S → T` be morphisms of simplicial presheaves over `M`, and let `H` be a homotopy from
`f` to `g` relative to the constant simplices on the vertices. For each open subset `U` of some
`ℝ^d` and each parameter `t ∈ U` the homotopy gives a homotopy of the maps between the simplicial
sets of the simplices over `U`. So the prism operator `(P α)(σ)_t = ∑_i (-1)^i α(h_i(σ))_t` is
defined for families of linear maps on the simplices. It maps cochains in the sense of sheaves to
such cochains, and it satisfies the homotopy formula `D(P α) + P(D α) = U_B ⋆ g^* α - f^* α ⋆ U_A`
of Lemma 8.2 with the gauges `U_A = P r_A`. The gauge `U_A` is a closed isomorphism from `g^* A` to
`f^* A`. The identities hold for each parameter, because they hold for simplicial sets. The
smoothness of `P α` and the inverse of the gauge are obtained from the values on the simplices over
the point.

The prism operator is natural: if morphisms `i : S' → S` and `j : T' → T` and homotopies `H'` and
`H` satisfy `j(H'(σ, τ)) = H(i(σ), τ)`, then `P_{H'}(j^* α) = i^*(P_H α)`. This is used for the
restriction to open subsets of `M`.

## Main definitions

* `SimplicialPresheaf.RelativeHomotopy.atParameter`: the homotopy which belongs to a parameter.
* `SimplicialPresheaf.Family.prism`: the prism operator on families.
* `SheafRep.gauge`, `SheafRep.gaugeIso`: the gauge as a cochain and as a closed isomorphism.
* `SheafRep.pullbackHomotopy`: the homotopy of dg functors from `g^*` to `f^*`.

## Main results

* `BundleCochain.prism_pullback`, `SimplicialPresheaf.Family.prism_pullback`: the prism operator is
  natural.
* `SimplicialPresheaf.prism_mem_morphisms`: the prism operator on normalized cochains in the sense
  of sheaves.
* `SheafRep.D_prism`: the homotopy formula.
-/

@[expose] public section

open CategoryTheory HomologicalComplex Opposite
open scoped ContDiff Manifold Simplicial

noncomputable section

namespace GlobalResolutions

open Kernel.Bar (TestOpen)
open Kernel.Bar.TestOpen GradedBundle BundleCochain SimplicialPresheaf SmoothSimplicialSet

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace BundleCochain

variable {S T S' T' : SmoothSimplicialSet.{u} I M} {V W : GradedBundle.{v} I M}

/-- The value of `P α` at a simplex, read at given points of `M`. -/
theorem prism_app {f g : S ⟶ T} (h : PointedHomotopy f g) (α : BundleCochain T V W) {n : ℕ}
    (σ : S.space _⦋n⦌) {y z : M} (hy : S.vertex (Fin.last n) σ = y) (hz : S.vertex 0 σ = z) :
    (prism h α).app σ hy hz = ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val •
      α.app (h.simplex i σ) ((h.vertex_simplex_last i σ).trans hy)
        ((h.vertex_simplex_zero i σ).trans hz) := by
  subst hy hz
  rfl

/-- The prism operator is natural. Let `h'` be a homotopy of maps from `S'` to `T'` and `h` a
homotopy of maps from `S` to `T`, and let `i : S' → S` and `j : T' → T` be simplicial maps over `M`
with `j(h'(σ, τ)) = h(i(σ), τ)`. Then `P_{h'}(j^* α) = i^*(P_h α)`. -/
theorem prism_pullback {f g : S ⟶ T} {f' g' : S' ⟶ T'} (h : PointedHomotopy f g)
    (h' : PointedHomotopy f' g') {i : S'.space ⟶ S.space}
    (hi : ∀ x, S.base (i.app _ x) = S'.base x) {j : T'.space ⟶ T.space}
    (hj : ∀ x, T.base (j.app _ x) = T'.base x)
    (e : ∀ (n : ℕ) (σ : S'.space _⦋n⦌) (τ : Δ[1] _⦋n⦌),
      j.app _ (h'.toHomotopy.h.app _ (σ, τ)) = h.toHomotopy.h.app _ (i.app _ σ, τ))
    (α : BundleCochain T V W) : prism h' (pullback j hj α) = pullback i hi (prism h α) := by
  refine BundleCochain.ext (funext fun n => funext fun σ => ?_)
  refine Eq.trans ?_ (prism_app h α (i.app _ σ) (vertex_app hi _ σ) (vertex_app hi _ σ)).symm
  rw [prism_val]
  refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
  rw [pullback_app]
  have e' : j.app _ (h'.simplex k σ) = h.simplex k (i.app _ σ) := by
    refine (e (n + 1) _ _).trans (congrArg (fun x => h.toHomotopy.h.app _ (x, _)) ?_)
    exact SSet.σ_naturality_apply i k σ
  exact app_congr α e' _ _

end BundleCochain

namespace SimplicialPresheaf

variable {S T S' T' : SimplicialPresheaf.{u} I M} {U : TestOpen} {V W Z : GradedBundle.{v} I M}
  {m l : ℤ}

/-- A relative homotopy between morphisms of simplicial presheaves gives a homotopy of the maps of
the simplices over `U` which is constant on the vertices, for each parameter `t ∈ U`. -/
def RelativeHomotopy.atParameter {f g : S ⟶ T} (h : RelativeHomotopy f g) (t : U.domain) :
    PointedHomotopy (Hom.atParameter f t) (Hom.atParameter g t) where
  toHomotopy := h.homotopy U
  smooth := by
    rintro _ _ x ⟨σ, hσ⟩ τ
    exact ⟨_, fun s => congrArg (fun y => (h.homotopy U).h.app _ (y, τ)) (hσ s)⟩
  pointed := (Raw.pointed_iff_constant _).mpr fun _ x τ θ => h.relative x τ θ

namespace Family

variable {f g : S ⟶ T} (h : RelativeHomotopy f g)

/-- The prism operator `(P α)(σ)_t = ∑_{i=0}^{n} (-1)^i α(h_i(σ))_t` on families of linear maps, for
a simplex `σ` of dimension `n` over `U` and `t ∈ U`. Here `h_i(σ)` is the simplex `H(s_i σ, τ_i)`
over `U` of dimension `n + 1`, where `H` is the relative homotopy. -/
def prism : Family T V W →ₗ[ℝ] Family S V W where
  toFun α := fun _ n σ t => (BundleCochain.prism (h.atParameter t) (α.atParameter t)).val n σ
  map_add' α β := ext_parameter fun _ t =>
    map_add (BundleCochain.prism (h.atParameter t)) (α.atParameter t) (β.atParameter t)
  map_smul' c α := ext_parameter fun _ t =>
    map_smul (BundleCochain.prism (h.atParameter t)) c (α.atParameter t)

/-- For each parameter the prism operator is that of the simplicial sets of the simplices over
`U`. -/
theorem atParameter_prism (α : Family T V W) (t : U.domain) :
    (prism h α).atParameter t = BundleCochain.prism (h.atParameter t) (α.atParameter t) := rfl

/-- The values on the simplices over the point are compatible with the prism operators. -/
theorem pointValues_prism (α : Family T V W) :
    (prism h α).pointValues = BundleCochain.prism h.toPointedHomotopy α.pointValues := rfl

/-- The prism operator preserves the natural families. -/
theorem IsNatural.prism {α : Family T V W} (hα : α.IsNatural) :
    (Family.prism h α).IsNatural := by
  refine isNatural_iff.mpr fun U U' φ t => ?_
  rw [atParameter_prism, atParameter_prism, ← isNatural_iff.mp hα φ t]
  exact (BundleCochain.prism_pullback (h.atParameter t) (h.atParameter (φ.toFun t))
    (S.pullMap φ t).base_map (T.pullMap φ t).base_map (fun _ σ τ => (h.natural φ σ τ).symm)
    (α.atParameter t)).symm

/-- The prism operator preserves the cochains in the sense of sheaves. -/
theorem prism_mem_cochains {α : Family T V W} (hα : α ∈ cochains T V W) :
    prism h α ∈ cochains S V W := by
  have h' : (prism h α).IsNatural := hα.2.prism h
  refine ⟨?_, h'⟩
  rw [← h'.ofValues_pointValues, pointValues_prism]
  exact ((hα.1.pointValues hα.2).prism h.toPointedHomotopy).ofValues

/-- The prism operator is natural. Let `h'` be a relative homotopy of morphisms from `S'` to `T'`
and `h` a relative homotopy of morphisms from `S` to `T`, and let `i : S' ⟶ S` and `j : T' ⟶ T` be
morphisms with `j(h'(σ, τ)) = h(i(σ), τ)`. Then `P_{h'}(j^* α) = i^*(P_h α)`. -/
theorem prism_pullback {f' g' : S' ⟶ T'} (h' : RelativeHomotopy f' g') {i : S' ⟶ S} {j : T' ⟶ T}
    (e : ∀ {U : TestOpen} {n : ℕ} (σ : S'.Simplex U n) (τ : Δ[1] _⦋n⦌),
      Hom.app j ((h'.homotopy U).h.app _ (σ, τ)) = (h.homotopy U).h.app _ (Hom.app i σ, τ))
    (α : Family T V W) : prism h' (α.pullback j) = (prism h α).pullback i :=
  ext_parameter fun _ t => BundleCochain.prism_pullback (h.atParameter t) (h'.atParameter t)
    (Hom.atParameter i t).base_map (Hom.atParameter j t).base_map (fun _ σ τ => e σ τ)
    (α.atParameter t)

end Family

/-- The prism operator maps the normalized cochains of total degree `m` to those of total degree
`m - 1`. -/
theorem prism_mem_morphisms {f g : S ⟶ T} (h : RelativeHomotopy f g) {α : Family T V W}
    (hα : α ∈ morphisms T V W m) : Family.prism h α ∈ morphisms S V W (m - 1) :=
  (mem_morphisms_iff_atParameter (Family.prism_mem_cochains h hα.1)).mpr fun U t =>
    BundleCochain.prism_mem_morphisms (h.atParameter t)
      ((mem_morphisms_iff_atParameter hα.1).mp hα U t)

end SimplicialPresheaf

namespace SheafRep

variable {S T : SimplicialPresheaf.{u} I M} {f g : S ⟶ T} (h : RelativeHomotopy f g)

/-- The gauge `U_A = P r_A` of a representation `A` of `T` for a relative homotopy from `f` to `g`.
It is a morphism of degree zero from `g^* A` to `f^* A`. -/
def gauge (A : SheafRep.{u, v} T) : Family S A.bundle A.bundle := Family.prism h A.r

variable (A B : SheafRep.{u, v} T)

/-- The gauge is a normalized cochain of total degree zero. -/
theorem gauge_mem_morphisms : gauge h A ∈ morphisms S A.bundle A.bundle 0 :=
  (mem_morphisms_iff_atParameter (Family.prism_mem_cochains h A.mem_cochains)).mpr fun _ t =>
    Rep.gauge_mem_morphisms (h.atParameter t) (A.atParameter t)

/-- The values of the gauge on the simplices over the point are the gauge of the corresponding
representation of the smooth simplicial set. -/
theorem pointValues_gauge :
    (gauge h A).pointValues = Rep.gauge h.toPointedHomotopy A.toRep := rfl

variable {A B} in
/-- The homotopy formula. For a cochain `α` of total degree `m` with values in the linear maps from
the bundle of `A` to the bundle of `B`, `D(P α) + P(D α) = U_B ⋆ g^* α - f^* α ⋆ U_A`. Here `P α` is
considered as a morphism from `g^* A` to `f^* B`. -/
theorem D_prism {m l : ℤ} (hl : l + 1 = m) {α : Family T A.bundle B.bundle}
    (hα : α.HasDegree m) :
    D (pullback g A) (pullback f B) l (Family.prism h α) + Family.prism h (D A B m α) =
      (gauge h B).conv (α.pullback g) - (α.pullback f).conv (gauge h A) :=
  Family.ext_parameter fun U t => Rep.D_prism (A := A.atParameter t) (B := B.atParameter t)
    (h.atParameter t) hl (hα U t)

/-- The gauge is closed. -/
theorem D_gauge : D (pullback g A) (pullback f A) 0 (gauge h A) = 0 :=
  Family.ext_parameter fun _ t => Rep.D_gauge (h.atParameter t) (A.atParameter t)

/-- The inverse of the gauge `U_A`. Its value on a simplex `σ` over `U` at the parameter `t ∈ U` is
the value of the geometric series `∑_i (1 - U_A)^{⋆ i}` on the simplex `t^* σ` over the point. -/
def gaugeInverse : morphisms S A.bundle A.bundle 0 :=
  (morphismsEquiv S A.bundle A.bundle 0).symm
    ⟨inverse (Rep.gauge h.toPointedHomotopy A.toRep),
      inverse_mem_morphisms (Rep.gauge_mem_morphisms h.toPointedHomotopy A.toRep)⟩

/-- On the simplices over the point the inverse of the gauge is the geometric series. -/
theorem pointValues_gaugeInverse : (gaugeInverse h A).1.pointValues =
    inverse (Rep.gauge h.toPointedHomotopy A.toRep) :=
  Family.pointValues_ofValues _

/-- The gauge as a closed isomorphism of degree zero from `g^* A` to `f^* A`. -/
def gaugeIso : DGCategory.ClosedIso ℝ (pullback g A) (pullback f A) :=
  DGCategory.ClosedIso.ofInverse
    (⟨gauge h A, gauge_mem_morphisms h A⟩ : morphisms S A.bundle A.bundle 0)
    (gaugeInverse h A)
    (Subtype.ext ((homComplex_d_apply (zero_add 1) _).trans (D_gauge h A)))
    ((morphismsEquiv S A.bundle A.bundle 0).injective (Subtype.ext (by
      refine Eq.trans ?_ Family.pointValues_one.symm
      refine (congrArg₂ (· ⋆ ·) (pointValues_gaugeInverse h A) (pointValues_gauge h A)).trans ?_
      exact inverse_conv (Rep.gauge_mem_morphisms h.toPointedHomotopy A.toRep).2
        (Rep.gauge_vertex h.toPointedHomotopy A.toRep))))
    ((morphismsEquiv S A.bundle A.bundle 0).injective (Subtype.ext (by
      refine Eq.trans ?_ Family.pointValues_one.symm
      refine (congrArg₂ (· ⋆ ·) (pointValues_gauge h A) (pointValues_gaugeInverse h A)).trans ?_
      exact conv_inverse (Rep.gauge_mem_morphisms h.toPointedHomotopy A.toRep).2
        (Rep.gauge_vertex h.toPointedHomotopy A.toRep))))

/-- The prism operator on the normalized cochains of total degree `m`. -/
def prismHom (V W : GradedBundle.{v} I M) {m n : ℤ} (hn : n + 1 = m) :
    morphisms T V W m →ₗ[ℝ] morphisms S V W n :=
  (Family.prism h).restrict fun _ hα => by
    have h' := SimplicialPresheaf.prism_mem_morphisms h hα
    rwa [← hn, add_sub_cancel_right] at h'

/-- A relative homotopy from `f` to `g` gives a homotopy from the dg functor `g^*` to the dg functor
`f^*`. It consists of the gauges and of the prism operators. -/
def pullbackHomotopy :
    (pullbackFunctor g : DGFunctor ℝ (SheafRep.{u, v} T) (SheafRep.{u, v} S)).Homotopy
      (pullbackFunctor f) where
  iso := gaugeIso h
  hom A B _ _ hn := prismHom h A.bundle B.bundle hn
  comm A B {l m n} hl hn α := by
    refine Subtype.ext (Eq.trans ?_ (D_prism h hl α.2.2.2))
    exact congrArg₂ (· + ·) (homComplex_d_apply hl _)
      (congrArg (Family.prism h) (homComplex_d_apply hn α))

end SheafRep

end GlobalResolutions
