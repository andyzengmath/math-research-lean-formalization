module

public import GlobalResolutions.SimplicialPresheaves

/-!
# Operations on the cochains of a simplicial presheaf

Let `S` be a presheaf of simplicial sets over `M` on the category of open subsets of the spaces
`ℝ^d`. A cochain on `S` in the sense of sheaves assigns to each `n`-simplex `σ` over `U` a smooth
map `α(σ)` of vector bundles over `U`, naturally in `U`. The product, the differential and the
identity of such cochains are defined by the same formulas as for cochains on a simplicial set, for
each parameter `t ∈ U`. For example the product is
`(α ⋆ β)(σ)_t = ∑_{p + r = n} (-1)^{q r} α(σ[0,…,p])_t β(σ[p,…,n])_t`, where `q` is the internal
degree of `α(σ[0,…,p])`.

To make this precise, we consider for each `t ∈ U` the simplicial set of the simplices over `U`,
together with the map which assigns to a vertex over `U` its point of `M` at the parameter `t`. A
family of linear maps on the simplices of `S` is the same as a cochain on each of these simplicial
sets. So the algebraic laws hold because they hold for each parameter. The correspondence between
the cochains in the sense of sheaves and the smooth cochains on the smooth simplicial set of `S`
respects the operations, the total degree and the normalization.

## Main definitions

* `SimplicialPresheaf.atParameter`, `SimplicialPresheaf.Family.atParameter`: the simplicial set over
  `M` and the cochain which belong to a parameter `t ∈ U`.
* `SimplicialPresheaf.Family.conv`, `SimplicialPresheaf.Family.differential`,
  `SimplicialPresheaf.Family.one`: the operations.
* `SimplicialPresheaf.Family.pullback`: the pull-back along a morphism of simplicial presheaves.
* `SimplicialPresheaf.Family.HasDegree`, `SimplicialPresheaf.Family.IsNormalized`: the total degree,
  and the vanishing on degenerate simplices of positive dimension.
* `SimplicialPresheaf.morphisms`: the normalized cochains of a given total degree.

## Main results

* `SimplicialPresheaf.Family.pointValues_conv`,
  `SimplicialPresheaf.Family.pointValues_differential`,
  `SimplicialPresheaf.Family.pointValues_one`, `SimplicialPresheaf.Family.pointValues_pullback`: the
  values on the simplices over the point are compatible with the operations.
* `SimplicialPresheaf.Family.conv_mem_cochains` and similar theorems: the operations preserve the
  cochains in the sense of sheaves.
* `SimplicialPresheaf.morphismsEquiv`: the correspondence for normalized cochains of a given total
  degree.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped ContDiff Manifold Simplicial

noncomputable section

namespace GlobalResolutions

open Kernel.Bar (TestOpen)
open Kernel.Bar.TestOpen GradedBundle BundleCochain

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace SimplicialPresheaf

variable {S T R : SimplicialPresheaf.{u} I M} {U U' : TestOpen} {n : ℕ}
  {V W Z : GradedBundle.{v} I M} {m l : ℤ}

variable (S) in
/-- For a parameter `t ∈ U`, the simplicial set of the simplices over `U` together with the map
which assigns to a vertex over `U` its point of `M` at the parameter `t`. Here only the constant
families of simplices are considered as smooth. -/
def atParameter (t : U.domain) : SmoothSimplicialSet.{u} I M where
  space := S.toFunctor.obj (op U)
  base x := S.base x t
  IsSmooth x := ∃ σ, ∀ s, x s = σ
  smooth_map := by
    rintro _ _ x ⟨σ, hσ⟩ m θ
    exact ⟨_, fun s => congrArg _ (hσ s)⟩
  smooth_comp := by
    rintro _ _ x ⟨σ, hσ⟩ _ φ _
    exact ⟨σ, fun s => hσ _⟩
  smooth_base := by
    rintro _ x ⟨σ, hσ⟩
    simp only [hσ]
    exact contMDiff_const

/-- A morphism of simplicial presheaves over `M` gives a morphism of simplicial sets over `M` for
each parameter `t ∈ U`. -/
def Hom.atParameter (f : S ⟶ T) (t : U.domain) : S.atParameter t ⟶ T.atParameter t where
  map := (Hom.toNatTrans f).app (op U)
  base_map x := congrFun (Hom.base_app f x) t
  smooth := by
    rintro _ _ x ⟨σ, hσ⟩
    exact ⟨_, fun s => congrArg _ (hσ s)⟩

variable (S) in
/-- For a smooth map `φ : U' → U` and `t ∈ U'`, the pull-back `σ ↦ φ^* σ` as a morphism from the
simplicial set of the simplices over `U`, at the parameter `φ(t)`, to the simplicial set of the
simplices over `U'`, at the parameter `t`. -/
def pullMap (φ : U' ⟶ U) (t : U'.domain) : S.atParameter (φ.toFun t) ⟶ S.atParameter t where
  map := S.toFunctor.map φ.op
  base_map x := S.base_map φ x t
  smooth := by
    rintro _ _ x ⟨σ, hσ⟩
    exact ⟨_, fun s => congrArg _ (hσ s)⟩

variable (S) in
/-- For a parameter `t ∈ U`, the map `σ ↦ t^* σ` as a morphism from the simplicial set of the
simplices over `U` to the smooth simplicial set of the simplices over the point. -/
def evalMap (t : U.domain) : S.atParameter t ⟶ S.toSmoothSimplicialSet where
  map := S.toFunctor.map (pointAt t).op
  base_map x := S.base_map (pointAt t) x origin
  smooth := by
    rintro U' n x ⟨σ, hσ⟩
    let φ : ofChart U' ⟶ U := ofContMDiff (fun _ => t) contMDiff_const
    exact ⟨pull φ σ, fun s => (congrArg (eval t) (hσ s)).trans (eval_pull φ s σ).symm⟩

namespace Family

/-- The values of a family `α` at a parameter `t ∈ U`, as a cochain on the simplicial set of the
simplices over `U`. -/
def atParameter (α : Family S V W) (t : U.domain) : BundleCochain (S.atParameter t) V W :=
  ⟨fun n σ => α U n σ t⟩

/-- Two families are equal if their values at each parameter are equal. -/
theorem ext_parameter {α β : Family S V W}
    (h : ∀ (U : TestOpen) (t : U.domain), α.atParameter t = β.atParameter t) : α = β :=
  funext fun U => funext fun n => funext fun σ => funext fun t =>
    congrArg (fun a => a.val n σ) (h U t)

/-- For a fixed parameter there is no condition of smoothness. -/
theorem isSmooth_atParameter (α : Family S V W) (t : U.domain) : (α.atParameter t).IsSmooth := by
  rintro _ n x ⟨σ, hσ⟩ _ _ _
  obtain rfl : x = fun _ => σ := funext hσ
  exact contMDiffAt_const

section Operations

/-- The product of families of linear maps on the simplices of `S`. For each parameter it is the
product `⋆` of cochains, see `conv_apply`. -/
def conv (α : Family S W Z) (β : Family S V W) : Family S V Z :=
  fun _ n σ t => (α.atParameter t ⋆ β.atParameter t).val n σ

/-- The differential of a family of linear maps on the simplices of `S`. For each parameter it is
the differential of cochains, see `differential_apply_succ`. -/
def differential (α : Family S V W) : Family S V W :=
  fun _ n σ t => (BundleCochain.differential (α.atParameter t)).val n σ

variable (S V) in
/-- The identity family: the identity of the pull-back of `V` for a vertex, and zero for simplices
of positive dimension. -/
def one : Family S V V :=
  fun _ n σ t => (1 : BundleCochain (S.atParameter t) V V).val n σ

/-- The pull-back `(f^* α)(σ) = α(f σ)` along a morphism of simplicial presheaves over `M`. -/
def pullback (f : S ⟶ T) (α : Family T V W) : Family S V W :=
  fun _ n σ t => (BundleCochain.pullback (Hom.atParameter f t).map (Hom.atParameter f t).base_map
    (α.atParameter t)).val n σ

/-- The product is `(α ⋆ β)(σ)_t = ∑_{p + r = n} (-1)^{q r} α(σ[0,…,p])_t β(σ[p,…,n])_t`, where `q`
is the internal degree of `α(σ[0,…,p])`. -/
theorem conv_apply (α : Family S W Z) (β : Family S V W) (σ : S.Simplex U n) (t : U.domain) :
    α.conv β U n σ t = Raw.splits n fun p r h => comp
      (twist r ((α U p (Prism.slice 0 p (by omega) σ) t).read
        (SmoothSimplicialSet.vertex_front_last (S := S.atParameter t) h σ)
        (SmoothSimplicialSet.vertex_front_zero (S := S.atParameter t) h σ)))
      ((β U r (Prism.slice p r h.le σ) t).read
        (SmoothSimplicialSet.vertex_back_last (S := S.atParameter t) h σ)
        (SmoothSimplicialSet.vertex_back_zero (S := S.atParameter t) h σ)) := rfl

/-- The differential is `(δ α)(σ)_t = ∑_{i=1}^{p} (-1)^i α(d_i σ)_t` for a simplex `σ` of dimension
`p + 1`. -/
theorem differential_apply_succ (α : Family S V W) (σ : S.Simplex U (n + 1)) (t : U.domain) :
    α.differential U (n + 1) σ t = ∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) •
      (α U n ((S.toFunctor.obj (op U)).δ i.castSucc.succ σ) t).read
        (SmoothSimplicialSet.vertex_inner_last (S := S.atParameter t) i σ)
        (SmoothSimplicialSet.vertex_inner_zero (S := S.atParameter t) i σ) := rfl

end Operations

section Laws

variable (α α' : Family S W Z) (β β' : Family S V W) (c : ℝ)

theorem add_conv : (α + α').conv β = α.conv β + α'.conv β :=
  ext_parameter fun _ t =>
    BundleCochain.add_conv (α.atParameter t) (α'.atParameter t) (β.atParameter t)

theorem conv_add : α.conv (β + β') = α.conv β + α.conv β' :=
  ext_parameter fun _ t =>
    BundleCochain.conv_add (α.atParameter t) (β.atParameter t) (β'.atParameter t)

theorem smul_conv : (c • α).conv β = c • α.conv β :=
  ext_parameter fun _ t => BundleCochain.smul_conv c (α.atParameter t) (β.atParameter t)

theorem conv_smul : α.conv (c • β) = c • α.conv β :=
  ext_parameter fun _ t => BundleCochain.conv_smul c (α.atParameter t) (β.atParameter t)

/-- The product of families is associative. -/
theorem conv_assoc {Z' : GradedBundle.{v} I M} (γ : Family S Z Z') :
    (γ.conv α).conv β = γ.conv (α.conv β) :=
  ext_parameter fun _ t =>
    BundleCochain.conv_assoc (γ.atParameter t) (α.atParameter t) (β.atParameter t)

/-- The identity family is a unit from the left. -/
theorem one_conv : (one S W).conv β = β :=
  ext_parameter fun _ t => BundleCochain.one_conv (β.atParameter t)

/-- The identity family is a unit from the right. -/
theorem conv_one : β.conv (one S V) = β :=
  ext_parameter fun _ t => BundleCochain.conv_one (β.atParameter t)

variable (f : S ⟶ T) (γ γ' : Family T V W)

theorem pullback_add : (γ + γ').pullback f = γ.pullback f + γ'.pullback f :=
  ext_parameter fun _ t => map_add (BundleCochain.pullback (Hom.atParameter f t).map
    (Hom.atParameter f t).base_map) (γ.atParameter t) (γ'.atParameter t)

theorem pullback_smul : (c • γ).pullback f = c • γ.pullback f :=
  ext_parameter fun _ t => map_smul (BundleCochain.pullback (Hom.atParameter f t).map
    (Hom.atParameter f t).base_map) c (γ.atParameter t)

/-- The pull-back is compatible with the product. -/
theorem pullback_conv (γ : Family T W Z) (γ' : Family T V W) :
    (γ.conv γ').pullback f = (γ.pullback f).conv (γ'.pullback f) :=
  ext_parameter fun _ t => BundleCochain.pullback_conv (Hom.atParameter f t).map
    (Hom.atParameter f t).base_map (γ.atParameter t) (γ'.atParameter t)

/-- The pull-back of the identity family is the identity family. -/
theorem pullback_one : (one T V).pullback f = one S V :=
  ext_parameter fun _ t => BundleCochain.pullback_one (Hom.atParameter f t).map
    (Hom.atParameter f t).base_map

/-- The pull-back of families along a composition. -/
theorem pullback_comp {R : SimplicialPresheaf.{u} I M} (g : T ⟶ R) (γ : Family R V W) :
    γ.pullback (f ≫ g) = (γ.pullback g).pullback f :=
  ext_parameter fun _ t => BundleCochain.pullback_comp (Hom.atParameter f t).map
    (Hom.atParameter f t).base_map (Hom.atParameter g t).map (Hom.atParameter g t).base_map
    (γ.atParameter t)

end Laws

section PointValues

/-- The values on the simplices over the point are compatible with the product. -/
theorem pointValues_conv (α : Family S W Z) (β : Family S V W) :
    (α.conv β).pointValues = α.pointValues ⋆ β.pointValues := rfl

/-- The values on the simplices over the point are compatible with the differential. -/
theorem pointValues_differential (α : Family S V W) :
    α.differential.pointValues = BundleCochain.differential α.pointValues := by
  ext n σ : 3
  cases n <;> rfl

/-- The values of the identity family on the simplices over the point form the identity cochain. -/
theorem pointValues_one : (one S V).pointValues = 1 := by
  ext n σ : 3
  cases n <;> rfl

/-- The values on the simplices over the point are compatible with pull-backs. -/
theorem pointValues_pullback (f : S ⟶ T) (α : Family T V W) : (α.pullback f).pointValues =
    BundleCochain.pullback (toSmooth.map f).map (toSmooth.map f).base_map α.pointValues := rfl

end PointValues

section Natural

/-- A family is natural if and only if for each smooth map `φ : U' → U` and each `t ∈ U'` the
pull-back of the cochain at the parameter `t` along the map `φ^*` from the simplices over `U` to the
simplices over `U'` is the cochain at the parameter `φ(t)`. -/
theorem isNatural_iff {α : Family S V W} : α.IsNatural ↔
    ∀ ⦃U U' : TestOpen⦄ (φ : U' ⟶ U) (t : U'.domain),
      BundleCochain.pullback (S.pullMap φ t).map (S.pullMap φ t).base_map (α.atParameter t) =
        α.atParameter (φ.toFun t) := by
  refine ⟨fun h U U' φ t => ?_, fun h U U' φ n σ t => ?_⟩
  · refine BundleCochain.ext (funext fun n => funext fun σ => ?_)
    exact (congrArg (fun a => a.read (vertex_pull φ _ σ t) (vertex_pull φ _ σ t)) (h φ σ t)).trans
      (Hom.read_read _ _ _ _ _)
  · have e := congrArg (fun a => (a.val n σ).read (vertex_pull φ _ σ t).symm
      (vertex_pull φ _ σ t).symm) (h φ t)
    exact (Hom.read_read _ _ _ _ _).symm.trans e

/-- The product of natural families is natural. -/
theorem IsNatural.conv {α : Family S W Z} {β : Family S V W} (hα : α.IsNatural)
    (hβ : β.IsNatural) : (α.conv β).IsNatural :=
  isNatural_iff.mpr fun _ _ φ t =>
    (BundleCochain.pullback_conv _ _ (α.atParameter t) (β.atParameter t)).trans
      (congrArg₂ (· ⋆ ·) (isNatural_iff.mp hα φ t) (isNatural_iff.mp hβ φ t))

/-- The differential of a natural family is natural. -/
theorem IsNatural.differential {α : Family S V W} (hα : α.IsNatural) :
    α.differential.IsNatural :=
  isNatural_iff.mpr fun _ _ φ t =>
    (BundleCochain.pullback_differential _ _ (α.atParameter t)).trans
      (congrArg BundleCochain.differential (isNatural_iff.mp hα φ t))

/-- The identity family is natural. -/
theorem isNatural_one : (one S V).IsNatural :=
  isNatural_iff.mpr fun _ _ _ _ => BundleCochain.pullback_one _ _

private theorem pullback_congr {A B : SmoothSimplicialSet.{u} I M} {f f' : A.space ⟶ B.space}
    (e : f = f') (hf : ∀ x, B.base (f.app _ x) = A.base x)
    (hf' : ∀ x, B.base (f'.app _ x) = A.base x) (α : BundleCochain B V W) :
    BundleCochain.pullback f hf α = BundleCochain.pullback f' hf' α := by
  subst e
  rfl

/-- The pull-back of a natural family is natural. -/
theorem IsNatural.pullback (f : S ⟶ T) {α : Family T V W} (hα : α.IsNatural) :
    (α.pullback f).IsNatural := by
  refine isNatural_iff.mpr fun U U' φ t => ?_
  have h := BundleCochain.pullback_comp (Hom.atParameter f (φ.toFun t)).map
    (Hom.atParameter f (φ.toFun t)).base_map (T.pullMap φ t).map (T.pullMap φ t).base_map
    (α.atParameter t)
  rw [isNatural_iff.mp hα φ t] at h
  refine Eq.trans ?_ h
  refine (BundleCochain.pullback_comp (S.pullMap φ t).map (S.pullMap φ t).base_map
    (Hom.atParameter f t).map (Hom.atParameter f t).base_map (α.atParameter t)).symm.trans ?_
  exact pullback_congr ((Hom.toNatTrans f).naturality φ.op) _ _ _

/-- For a natural family the cochain at a parameter `t ∈ U` is the pull-back of the cochain on the
simplices over the point along the map `σ ↦ t^* σ`. -/
theorem IsNatural.atParameter_eq {α : Family S V W} (hα : α.IsNatural) (t : U.domain) :
    α.atParameter t =
      BundleCochain.pullback (S.evalMap t).map (S.evalMap t).base_map α.pointValues :=
  (isNatural_iff.mp hα (pointAt t) origin).symm

end Natural

section Smooth

/-- The product of two cochains in the sense of sheaves is such a cochain. -/
theorem conv_mem_cochains {α : Family S W Z} {β : Family S V W} (hα : α ∈ cochains S W Z)
    (hβ : β ∈ cochains S V W) : α.conv β ∈ cochains S V Z := by
  have h : (α.conv β).IsNatural := hα.2.conv hβ.2
  refine ⟨?_, h⟩
  rw [← h.ofValues_pointValues, pointValues_conv]
  exact ((hα.1.pointValues hα.2).conv (hβ.1.pointValues hβ.2)).ofValues

/-- The differential of a cochain in the sense of sheaves is such a cochain. -/
theorem differential_mem_cochains {α : Family S V W} (hα : α ∈ cochains S V W) :
    α.differential ∈ cochains S V W := by
  have h : α.differential.IsNatural := hα.2.differential
  refine ⟨?_, h⟩
  rw [← h.ofValues_pointValues, pointValues_differential]
  exact (hα.1.pointValues hα.2).differential.ofValues

/-- The identity family is a cochain in the sense of sheaves. -/
theorem one_mem_cochains : one S V ∈ cochains S V V := by
  refine ⟨?_, isNatural_one⟩
  rw [← isNatural_one.ofValues_pointValues, pointValues_one]
  exact isSmooth_one.ofValues

/-- The pull-back of a cochain in the sense of sheaves is such a cochain. -/
theorem pullback_mem_cochains (f : S ⟶ T) {α : Family T V W} (hα : α ∈ cochains T V W) :
    α.pullback f ∈ cochains S V W := by
  refine ⟨fun U n σ => ?_, hα.2.pullback f⟩
  exact (hα.1 U n (Hom.app f σ)).read
    (fun t => SmoothSimplicialSet.vertex_app (Hom.atParameter f t).base_map _ σ)
    fun t => SmoothSimplicialSet.vertex_app (Hom.atParameter f t).base_map _ σ

end Smooth

section Conditions

/-- A family has the total degree `m` if the maps `α(σ)_t` on the simplices `σ` of dimension `n`
have the internal degree `m - n`. -/
def HasDegree (α : Family S V W) (m : ℤ) : Prop :=
  ∀ (U : TestOpen) (t : U.domain), α.atParameter t ∈ grade (S.atParameter t) V W m

/-- A family is normalized if it vanishes on the degenerate simplices of positive dimension. -/
def IsNormalized (α : Family S V W) : Prop :=
  ∀ (U : TestOpen) (t : U.domain), (α.atParameter t).IsNormalized

/-- A natural family has the total degree `m` if and only if its values on the simplices over the
point have the total degree `m`. -/
theorem IsNatural.hasDegree_iff {α : Family S V W} (hα : α.IsNatural) :
    α.HasDegree m ↔ α.pointValues ∈ grade S.toSmoothSimplicialSet V W m :=
  ⟨fun h => h point origin, fun h _ t => hα.atParameter_eq t ▸ pullback_mem_grade _ _ h⟩

/-- A natural family is normalized if and only if its values on the simplices over the point are
normalized. -/
theorem IsNatural.isNormalized_iff {α : Family S V W} (hα : α.IsNatural) :
    α.IsNormalized ↔ α.pointValues.IsNormalized :=
  ⟨fun h => h point origin, fun h _ t => hα.atParameter_eq t ▸ h.pullback _ _⟩

end Conditions

end Family

section Morphisms

variable (S V W) in
/-- The normalized cochains of total degree `m` on `S` with values in the linear maps from `V` to
`W`, in the sense of sheaves. -/
def morphisms (m : ℤ) : Submodule ℝ (Family S V W) where
  carrier := {α | α ∈ cochains S V W ∧ α.IsNormalized ∧ α.HasDegree m}
  zero_mem' := ⟨zero_mem _, fun _ t => (normalized (S.atParameter t) V W).zero_mem,
    fun _ t => (grade (S.atParameter t) V W m).zero_mem⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1,
    fun U t => (normalized (S.atParameter t) V W).add_mem (ha.2.1 U t) (hb.2.1 U t),
    fun U t => (grade (S.atParameter t) V W m).add_mem (ha.2.2 U t) (hb.2.2 U t)⟩
  smul_mem' c _ ha := ⟨(cochains S V W).smul_mem c ha.1,
    fun U t => (normalized (S.atParameter t) V W).smul_mem c (ha.2.1 U t),
    fun U t => (grade (S.atParameter t) V W m).smul_mem c (ha.2.2 U t)⟩

/-- A cochain in the sense of sheaves is normalized and of total degree `m` if and only if the
smooth cochain of its values on the simplices over the point is normalized and of total degree `m`.
-/
theorem mem_morphisms_iff {α : Family S V W} (hα : α ∈ cochains S V W) : α ∈ morphisms S V W m ↔
    α.pointValues ∈ BundleCochain.morphisms S.toSmoothSimplicialSet V W m := by
  rw [BundleCochain.mem_morphisms, ← hα.2.isNormalized_iff, ← hα.2.hasDegree_iff]
  exact and_congr_left' (iff_of_true hα (hα.1.pointValues hα.2))

/-- A cochain in the sense of sheaves is normalized and of total degree `m` if and only if this
holds for each parameter. -/
theorem mem_morphisms_iff_atParameter {α : Family S V W} (hα : α ∈ cochains S V W) :
    α ∈ morphisms S V W m ↔ ∀ (U : TestOpen) (t : U.domain),
      α.atParameter t ∈ BundleCochain.morphisms (S.atParameter t) V W m :=
  ⟨fun h U t => BundleCochain.mem_morphisms.mpr
    ⟨α.isSmooth_atParameter t, h.2.1 U t, h.2.2 U t⟩, fun h =>
      ⟨hα, fun U t => (h U t).1.2, fun U t => (h U t).2⟩⟩

variable (S V W m) in
/-- The normalized cochains of total degree `m` in the sense of sheaves correspond to the smooth
normalized cochains of total degree `m` on the smooth simplicial set of `S`. -/
def morphismsEquiv :
    morphisms S V W m ≃ₗ[ℝ] BundleCochain.morphisms S.toSmoothSimplicialSet V W m where
  toFun α := ⟨α.1.pointValues, (mem_morphisms_iff α.2.1).mp α.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun β := ⟨Family.ofValues β.1,
    (mem_morphisms_iff ⟨β.2.1.1.ofValues, Family.isNatural_ofValues β.1⟩).mpr
      ((Family.pointValues_ofValues β.1).symm ▸ β.2)⟩
  left_inv α := Subtype.ext α.2.1.2.ofValues_pointValues
  right_inv β := Subtype.ext (Family.pointValues_ofValues β.1)

/-- The product of normalized cochains of total degrees `m` and `l` is normalized of total degree
`m + l`. -/
theorem conv_mem_morphisms {α : Family S W Z} {β : Family S V W} (hα : α ∈ morphisms S W Z m)
    (hβ : β ∈ morphisms S V W l) : α.conv β ∈ morphisms S V Z (m + l) :=
  ⟨Family.conv_mem_cochains hα.1 hβ.1, fun U t => (hα.2.1 U t).conv (hβ.2.1 U t),
    fun U t => conv_mem_grade (hα.2.2 U t) (hβ.2.2 U t)⟩

/-- The identity cochain is normalized of total degree zero. -/
theorem one_mem_morphisms : Family.one S V ∈ morphisms S V V 0 :=
  ⟨Family.one_mem_cochains, fun _ _ => isNormalized_one, fun _ _ => one_mem_grade⟩

/-- The pull-back along a morphism of simplicial presheaves preserves the normalized cochains of
total degree `m`. -/
theorem pullback_mem_morphisms (f : S ⟶ T) {α : Family T V W} (hα : α ∈ morphisms T V W m) :
    α.pullback f ∈ morphisms S V W m :=
  ⟨Family.pullback_mem_cochains f hα.1,
    fun U t => (hα.2.1 U t).pullback _ (Hom.atParameter f t).base_map,
    fun U t => pullback_mem_grade _ (Hom.atParameter f t).base_map (hα.2.2 U t)⟩

end Morphisms

end SimplicialPresheaf

end GlobalResolutions
