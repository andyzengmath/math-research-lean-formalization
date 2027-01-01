module

public import GlobalResolutions.RepresentationInvariance
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# The fibre complexes of representations up to homotopy

Let `(V, r)` be a representation up to homotopy of a smooth simplicial set over `M`. For each vertex
`x` the internal differential `r_0(x)` makes the fibre of the graded bundle `V` at the point of `x`
a cochain complex of finite dimensional real vector spaces. The transport `r_1(σ)` along an edge `σ`
is a chain map between two such complexes. The definition of a representation contains the condition
`GradedBundle.IsQuasiIso` on the transports, which is formulated with vectors of the total fibres.
In this file it is proved that this condition is equivalent to the condition that the chain map is a
quasi-isomorphism of cochain complexes.

A representation is regular if the dimensions of the cohomology spaces of its fibre complexes are
locally constant functions on `M`. Theorem 8.3 is proved here for the full subcategories of the
regular representations.

## Main definitions

* `GradedBundle.degreePart`, `GradedBundle.degreeProj`: the vectors of a given degree, and the
  projection onto them.
* `GradedBundle.IsDifferential`, `GradedBundle.fiberComplex`, `GradedBundle.fiberMap`: a fibre with
  a differential as a cochain complex, and the chain maps.
* `Rep.fiberComplex`, `Rep.transportMap`: the fibre complexes and the transports of a
  representation.
* `GradedBundle.IsRegular`, `Rep.IsRegular`: regular graded bundles with a differential, and regular
  representations.

## Main results

* `shortComplex_quasiIso_iff`, `cochainComplex_quasiIso_iff`: quasi-isomorphisms of complexes of
  modules in terms of elements.
* `GradedBundle.isQuasiIso_iff_quasiIso`: the comparison of the two conditions.
* `GradedBundle.finite_homology_fiberComplex`: the cohomology of a fibre is finite dimensional.
* `Rep.quasiIso_transportMap`: the transports are quasi-isomorphisms.
* `Rep.isQuasiEquivalence_pullback_regular`: Theorem 8.3 for the regular representations.
-/

@[expose] public section

open CategoryTheory HomologicalComplex
open scoped Simplicial

noncomputable section

namespace GlobalResolutions

universe u v

section Elements

variable {R : Type*} [Ring R]

/-- A map of short complexes of modules is a quasi-isomorphism if and only if it is injective and
surjective on homology, in terms of elements. -/
theorem shortComplex_quasiIso_iff {S₁ S₂ : ShortComplex (ModuleCat.{v} R)} (φ : S₁ ⟶ S₂) :
    ShortComplex.QuasiIso φ ↔
      (∀ x, S₁.g x = 0 → (∃ y, φ.τ₂ x = S₂.f y) → ∃ u, x = S₁.f u) ∧
        ∀ y, S₂.g y = 0 → ∃ x, S₁.g x = 0 ∧ ∃ u, y = φ.τ₂ x + S₂.f u := by
  let γ : ShortComplex.LeftHomologyMapData φ S₁.moduleCatLeftHomologyData
    S₂.moduleCatLeftHomologyData := default
  have hπ (S : ShortComplex (ModuleCat.{v} R)) (x : LinearMap.ker S.g.hom) :
      S.moduleCatLeftHomologyData.π x = 0 ↔ ∃ u, x.1 = S.f u := by
    refine (Submodule.Quotient.mk_eq_zero _).trans ?_
    exact exists_congr fun u => (eq_comm.trans Subtype.ext_iff)
  have hK (x : S₁.moduleCatLeftHomologyData.K) : (γ.φK x).1 = φ.τ₂ x.1 :=
    ConcreteCategory.congr_hom γ.commi x
  have hH (x : S₁.moduleCatLeftHomologyData.K) : γ.φH (S₁.moduleCatLeftHomologyData.π x) =
      S₂.moduleCatLeftHomologyData.π (γ.φK x) :=
    ConcreteCategory.congr_hom γ.commπ x
  have he (a b : S₂.moduleCatLeftHomologyData.K) (h : ∃ u, a.1 - b.1 = S₂.f u) :
      S₂.moduleCatLeftHomologyData.π a = S₂.moduleCatLeftHomologyData.π b :=
    sub_eq_zero.mp ((map_sub S₂.moduleCatLeftHomologyData.π.hom a b).symm.trans
      ((hπ S₂ (a - b)).mpr h))
  rw [γ.quasiIso_iff, ConcreteCategory.isIso_iff_bijective]
  refine and_congr ⟨fun h x hx hy => ?_, fun h => ?_⟩ ⟨fun h y hy => ?_, fun h => ?_⟩
  · refine (hπ S₁ ⟨x, hx⟩).mp (h ?_)
    rw [map_zero, hH]
    refine (hπ S₂ _).mpr ?_
    rw [hK]
    exact hy
  · refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    refine (hπ S₁ x).mpr (h x.1 x.2 ?_)
    have h' := (hπ S₂ (γ.φK x)).mp ((hH x).symm.trans hz)
    rwa [hK] at h'
  · obtain ⟨z, hz⟩ := h (S₂.moduleCatLeftHomologyData.π ⟨y, hy⟩)
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have e : S₂.moduleCatLeftHomologyData.π (⟨y, hy⟩ - γ.φK x) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hz.symm.trans (hH x)
    obtain ⟨u, hu⟩ := (hπ S₂ _).mp e
    refine ⟨x.1, x.2, u, ?_⟩
    rw [← hu, ← hK]
    exact (add_sub_cancel _ _).symm
  · intro z
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨x, hx, u, hu⟩ := h y.1 y.2
    refine ⟨S₁.moduleCatLeftHomologyData.π ⟨x, hx⟩, (hH _).trans (he _ ⟨y.1, y.2⟩ ⟨-u, ?_⟩)⟩
    rw [hK, hu, map_neg, sub_add_cancel_left]

end Elements

/-- A chain map of cochain complexes of modules is a quasi-isomorphism if and only if it is
injective and surjective on the cohomology in each degree, in terms of elements. -/
theorem cochainComplex_quasiIso_iff {R : Type*} [Ring R]
    {K L : CochainComplex (ModuleCat.{v} R) ℤ} (φ : K ⟶ L) :
    QuasiIso φ ↔ ∀ n : ℤ,
      (∀ x, K.d n (n + 1) x = 0 → (∃ y, φ.f n x = L.d (n - 1) n y) → ∃ u, x = K.d (n - 1) n u) ∧
        ∀ y, L.d n (n + 1) y = 0 →
          ∃ x, K.d n (n + 1) x = 0 ∧ ∃ u, y = φ.f n x + L.d (n - 1) n u := by
  rw [quasiIso_iff]
  refine forall_congr' fun n => ?_
  rw [quasiIsoAt_iff' φ (n - 1) n (n + 1) (by simp) (by simp)]
  exact shortComplex_quasiIso_iff _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace GradedBundle

variable {V W : GradedBundle.{v} I M} {y z : M}

section Degrees

variable (V) in
/-- The vectors of degree `n` of the total fibre at `y`. Their components in the fibres of the
bundles `V i` with `deg V_i ≠ n` are zero. -/
def degreePart (y : M) (n : ℤ) : Submodule ℝ (V.TotalFiber y) where
  carrier := {v | ∀ i, V.degree i ≠ n → v i = 0}
  zero_mem' _ _ := rfl
  add_mem' hv hw i h := (congrArg₂ (· + ·) (hv i h) (hw i h)).trans (add_zero _)
  smul_mem' c _ hv i h := (congrArg (c • ·) (hv i h)).trans (smul_zero c)

variable (V) in
/-- The projection of the total fibre at `y` onto the vectors of degree `n`. -/
def degreeProj (y : M) (n : ℤ) : V.TotalFiber y →ₗ[ℝ] V.TotalFiber y where
  toFun v i := if V.degree i = n then v i else 0
  map_add' v w := by
    funext i
    simp only [Pi.add_apply]
    split_ifs
    · rfl
    · exact (add_zero _).symm
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · rfl
    · exact (smul_zero _).symm

theorem degreeProj_mem (n : ℤ) (v : V.TotalFiber y) : degreeProj V y n v ∈ degreePart V y n :=
  fun _ h => ite_eq_right h

theorem degreeProj_of_mem {n : ℤ} {v : V.TotalFiber y} (hv : v ∈ degreePart V y n) :
    degreeProj V y n v = v := by
  funext i
  by_cases h : V.degree i = n
  · exact ite_eq_left h
  · exact (ite_eq_right h).trans (hv i h).symm

/-- Each vector of the total fibre is the sum of its components of all degrees. -/
theorem sum_degreeProj (v : V.TotalFiber y) :
    ∑ n ∈ Finset.univ.image V.degree, degreeProj V y n v = v := by
  funext i
  rw [Finset.sum_apply]
  exact (Finset.sum_eq_single (V.degree i) (fun n _ hn => ite_eq_right hn.symm) fun h =>
    absurd (Finset.mem_image_of_mem _ (Finset.mem_univ i)) h).trans (ite_eq_left rfl)

variable {f : V.Hom W y z} {q n m : ℤ}

/-- A homogeneous map of degree `q` maps the component of degree `n` of a vector `v` to the
component of degree `n + q` of the image of `v`. -/
theorem IsHomogeneous.act_degreeProj (hf : IsHomogeneous f q) (h : n + q = m)
    (v : V.TotalFiber y) : act f (degreeProj V y n v) = degreeProj W z m (act f v) := by
  funext j
  change ∑ i, f j i (if V.degree i = n then v i else 0) =
    if W.degree j = m then ∑ i, f j i (v i) else 0
  split_ifs with hj
  · refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rfl
    · rw [hf j i (by omega), _root_.zero_apply, _root_.zero_apply]
  · refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    · rw [hf j i (by omega), _root_.zero_apply]
    · exact map_zero _

/-- A homogeneous map of degree `q` maps the vectors of degree `n` to vectors of degree `n + q`. -/
theorem IsHomogeneous.act_mem (hf : IsHomogeneous f q) (h : n + q = m) {v : V.TotalFiber y}
    (hv : v ∈ degreePart V y n) : act f v ∈ degreePart W z m := by
  rw [← degreeProj_of_mem hv, hf.act_degreeProj h]
  exact degreeProj_mem _ _

end Degrees

/-- A differential on the fibre `V_y`: an endomorphism `d` of degree one with `d d = 0`. -/
structure IsDifferential (d : V.Hom V y y) : Prop where
  /-- The endomorphism has the degree one. -/
  isHomogeneous : IsHomogeneous d 1
  /-- The square is zero. -/
  comp_self : comp d d = 0

/-- The fibre `V_y` with a differential `d` as a cochain complex of real vector spaces. In degree
`n` it consists of the vectors of degree `n` of the total fibre. -/
def fiberComplex (d : V.Hom V y y) (hd : IsDifferential d) :
    CochainComplex (ModuleCat.{v} ℝ) ℤ where
  X n := ModuleCat.of ℝ (degreePart V y n)
  d n m := if h : n + 1 = m then ModuleCat.ofHom
    ((act d).restrict fun _ hv => hd.isHomogeneous.act_mem h hv) else 0
  shape _ _ h := dite_eq_right h
  d_comp_d' i j k hij hjk := by
    obtain rfl : i + 1 = j := hij
    obtain rfl : i + 1 + 1 = k := hjk
    rw [dite_eq_left rfl, dite_eq_left rfl]
    refine ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext ?_)
    exact (act_comp d d v.1).symm.trans (by rw [hd.comp_self, act_zero]; rfl)

/-- The differential of the fibre complex is the action of `d` on vectors. -/
theorem fiberComplex_d_apply {d : V.Hom V y y} (hd : IsDifferential d) {n m : ℤ} (h : n + 1 = m)
    (v : (fiberComplex d hd).X n) : ((fiberComplex d hd).d n m v).1 = act d v.1 := by
  change ((if h : n + 1 = m then ModuleCat.ofHom
    ((act d).restrict fun _ hv => hd.isHomogeneous.act_mem h hv) else 0 :
      ModuleCat.of ℝ (degreePart V y n) ⟶ ModuleCat.of ℝ (degreePart V y m)) v).1 = _
  rw [dite_eq_left h]
  rfl

variable {d : V.Hom V y y} {d' : W.Hom W z z} (hd : IsDifferential d) (hd' : IsDifferential d')
  {T : V.Hom W y z} (hT : IsHomogeneous T 0)

/-- A linear map `T : V_y → W_z` of degree zero with `d' T = T d` as a chain map of the fibre
complexes. -/
def fiberMap (h : comp d' T = comp T d) : fiberComplex d hd ⟶ fiberComplex d' hd' where
  f n := ModuleCat.ofHom ((act T).restrict fun _ hv => hT.act_mem (add_zero n) hv)
  comm' n m hnm := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext ?_)
    refine (fiberComplex_d_apply hd' hnm _).trans (Eq.trans ?_
      (congrArg (act T) (fiberComplex_d_apply hd hnm v)).symm)
    exact (act_comp d' T v.1).symm.trans ((congrArg (act · v.1) h).trans (act_comp T d v.1))

include hd hd' hT in
/-- The condition `IsQuasiIso` on the vectors of the total fibres is equivalent to the same
condition in each degree. -/
theorem isQuasiIso_iff_degrees : IsQuasiIso d d' T ↔ ∀ n : ℤ,
    (∀ v ∈ degreePart V y n, act d v = 0 →
      (∃ w ∈ degreePart W z (n - 1), act T v = act d' w) → ∃ u ∈ degreePart V y (n - 1),
        v = act d u) ∧
      ∀ w ∈ degreePart W z n, act d' w = 0 → ∃ v ∈ degreePart V y n, act d v = 0 ∧
        ∃ u ∈ degreePart W z (n - 1), w = act T v + act d' u := by
  have h₁ (n : ℤ) (v : V.TotalFiber y) :
      act d (degreeProj V y (n - 1) v) = degreeProj V y n (act d v) :=
    hd.isHomogeneous.act_degreeProj (sub_add_cancel n 1) v
  have h₂ (n : ℤ) (w : W.TotalFiber z) :
      act d' (degreeProj W z (n - 1) w) = degreeProj W z n (act d' w) :=
    hd'.isHomogeneous.act_degreeProj (sub_add_cancel n 1) w
  have h₃ (n : ℤ) (v : V.TotalFiber y) :
      act T (degreeProj V y n v) = degreeProj W z n (act T v) :=
    hT.act_degreeProj (add_zero n) v
  have h₄ (n : ℤ) {v : V.TotalFiber y} (hv : act d v = 0) : act d (degreeProj V y n v) = 0 := by
    rw [hd.isHomogeneous.act_degreeProj rfl, hv, map_zero]
  have h₅ (n : ℤ) {w : W.TotalFiber z} (hw : act d' w = 0) : act d' (degreeProj W z n w) = 0 := by
    rw [hd'.isHomogeneous.act_degreeProj rfl, hw, map_zero]
  refine ⟨fun h n => ⟨fun v hv hv' ⟨w, _, hw⟩ => ?_, fun w hw hw' => ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · obtain ⟨u, hu⟩ := h.injective v hv' ⟨w, hw⟩
    exact ⟨_, degreeProj_mem (n - 1) u, by rw [h₁, ← hu, degreeProj_of_mem hv]⟩
  · obtain ⟨v, hv, u, hu⟩ := h.surjective w hw'
    exact ⟨_, degreeProj_mem n v, h₄ n hv, _, degreeProj_mem (n - 1) u, by
      rw [h₃, h₂, ← map_add, ← hu, degreeProj_of_mem hw]⟩
  · rintro v hv ⟨w, hw⟩
    have h' (n : ℤ) : ∃ u, degreeProj V y n v = act d u := by
      obtain ⟨u, -, hu⟩ := (h n).1 _ (degreeProj_mem n v) (h₄ n hv)
        ⟨_, degreeProj_mem (n - 1) w, by rw [h₃, h₂, hw]⟩
      exact ⟨u, hu⟩
    choose u hu using h'
    exact ⟨_, (sum_degreeProj v).symm.trans
      ((Finset.sum_congr rfl fun n _ => hu n).trans (map_sum (act d) u _).symm)⟩
  · intro w hw
    have h' (n : ℤ) : ∃ v, act d v = 0 ∧ ∃ u, degreeProj W z n w = act T v + act d' u := by
      obtain ⟨v, -, hv, u, -, hu⟩ := (h n).2 _ (degreeProj_mem n w) (h₅ n hw)
      exact ⟨v, hv, u, hu⟩
    choose v hv u hu using h'
    refine ⟨∑ n ∈ Finset.univ.image W.degree, v n, ?_,
      ∑ n ∈ Finset.univ.image W.degree, u n, ?_⟩
    · rw [map_sum]
      exact Finset.sum_eq_zero fun n _ => hv n
    · rw [map_sum, map_sum, ← Finset.sum_add_distrib]
      exact (sum_degreeProj w).symm.trans (Finset.sum_congr rfl fun n _ => hu n)

/-- Let `T : V_y → W_z` be a linear map of degree zero which commutes with the differentials. The
condition `IsQuasiIso` on vectors is equivalent to the condition that `T` is a quasi-isomorphism of
the fibre complexes. -/
theorem isQuasiIso_iff_quasiIso (h : comp d' T = comp T d) :
    IsQuasiIso d d' T ↔ QuasiIso (fiberMap hd hd' hT h) := by
  rw [cochainComplex_quasiIso_iff, isQuasiIso_iff_degrees hd hd' hT]
  refine forall_congr' fun n => and_congr
    ⟨fun H v hv ⟨w, hw⟩ => ?_, fun H v hv hv' ⟨w, hw, e⟩ => ?_⟩
    ⟨fun H w hw => ?_, fun H w hw hw' => ?_⟩
  · obtain ⟨u, hu, e⟩ := H v.1 v.2
      ((fiberComplex_d_apply hd rfl v).symm.trans (congrArg Subtype.val hv))
      ⟨w.1, w.2, (congrArg Subtype.val hw).trans (fiberComplex_d_apply hd' (sub_add_cancel n 1) w)⟩
    exact ⟨⟨u, hu⟩, Subtype.ext
      (e.trans (fiberComplex_d_apply hd (sub_add_cancel n 1) ⟨u, hu⟩).symm)⟩
  · obtain ⟨u, hu⟩ := H ⟨v, hv⟩ (Subtype.ext ((fiberComplex_d_apply hd rfl _).trans hv'))
      ⟨⟨w, hw⟩, Subtype.ext
        (e.trans (fiberComplex_d_apply hd' (sub_add_cancel n 1) ⟨w, hw⟩).symm)⟩
    exact ⟨u.1, u.2, (congrArg Subtype.val hu).trans
      (fiberComplex_d_apply hd (sub_add_cancel n 1) u)⟩
  · obtain ⟨v, hv, hv', u, hu, e⟩ := H w.1 w.2
      ((fiberComplex_d_apply hd' rfl w).symm.trans (congrArg Subtype.val hw))
    exact ⟨⟨v, hv⟩, Subtype.ext ((fiberComplex_d_apply hd rfl _).trans hv'), ⟨u, hu⟩,
      Subtype.ext (e.trans (congrArg (act T v + ·)
        (fiberComplex_d_apply hd' (sub_add_cancel n 1) ⟨u, hu⟩).symm))⟩
  · obtain ⟨v, hv, u, hu⟩ := H ⟨w, hw⟩ (Subtype.ext ((fiberComplex_d_apply hd' rfl _).trans hw'))
    exact ⟨v.1, v.2, (fiberComplex_d_apply hd rfl v).symm.trans (congrArg Subtype.val hv), u.1, u.2,
      (congrArg Subtype.val hu).trans (congrArg (act T v.1 + ·)
        (fiberComplex_d_apply hd' (sub_add_cancel n 1) u))⟩

section Regular

instance (i : V.Index) (y : M) : FiniteDimensional ℝ (V.Fiber i y) :=
  Module.Finite.equiv
    (VectorBundle.continuousLinearEquivAt ℝ (V.Model i) (V.Fiber i) y).symm.toLinearEquiv

/-- The cohomology spaces of a fibre complex are finite dimensional. -/
theorem finite_homology_fiberComplex (n : ℤ) :
    Module.Finite ℝ ((fiberComplex d hd).homology n) := by
  have h : Module.Finite ℝ (((fiberComplex d hd).sc n).X₂) :=
    inferInstanceAs (Module.Finite ℝ (degreePart V y n))
  have h' : Module.Finite ℝ ((fiberComplex d hd).sc n).moduleCatLeftHomologyData.H :=
    inferInstanceAs (Module.Finite ℝ (_ ⧸ _))
  exact Module.Finite.equiv ((fiberComplex d hd).sc n).moduleCatHomologyIso.symm.toLinearEquiv

/-- A graded bundle `V` with a family `d` of endomorphisms of its fibres is regular if each `d y` is
a differential and if for each degree `n` the dimension of the cohomology space `H^n(V_y, d y)` is a
locally constant function of `y`. -/
def IsRegular (V : GradedBundle.{v} I M) (d : ∀ y, V.Hom V y y) : Prop :=
  ∃ hd : ∀ y, IsDifferential (d y), ∀ n : ℤ,
    IsLocallyConstant fun y => Module.finrank ℝ ((fiberComplex (d y) (hd y)).homology n)

end Regular

end GradedBundle

open GradedBundle SmoothSimplicialSet BundleCochain

namespace Rep

variable {S : SmoothSimplicialSet.{u} I M}

section Fibers

variable (A : Rep.{u, v} S)

/-- The internal differential of a representation on the fibre at a vertex is a differential. -/
theorem isDifferential_internal (x : S.space _⦋0⦌) {y : M} (h : S.base x = y) :
    IsDifferential (A.internal x h) where
  isHomogeneous j i hji := app_of_mem_grade A.degree x _ _ j i (by simpa using hji)
  comp_self := A.internal_comp_internal x h

/-- The transport along an edge has the degree zero. -/
theorem isHomogeneous_transport (σ : S.space _⦋1⦌) : IsHomogeneous (A.transport σ) 0 :=
  fun j i h => A.degree 1 σ j i (by simpa using h)

/-- The fibre complex of a representation at a vertex `x`. It is the fibre of the graded bundle at
the point of `x` with the internal differential `r_0(x)`. -/
def fiberComplex (x : S.space _⦋0⦌) {y : M} (h : S.base x = y) :
    CochainComplex (ModuleCat.{v} ℝ) ℤ :=
  GradedBundle.fiberComplex (A.internal x h) (A.isDifferential_internal x h)

/-- The transport `r_1(σ)` along an edge `σ` as a chain map from the fibre complex at the last
vertex to the fibre complex at the first vertex. -/
def transportMap (σ : S.space _⦋1⦌) : A.fiberComplex (S.space.δ 0 σ) (base_face_zero σ) ⟶
    A.fiberComplex (S.space.δ 1 σ) (base_face_one σ) :=
  fiberMap _ _ (A.isHomogeneous_transport σ) (A.internal_comp_transport σ)

/-- The transport along each edge is a quasi-isomorphism of the fibre complexes. -/
theorem quasiIso_transportMap (σ : S.space _⦋1⦌) : QuasiIso (A.transportMap σ) :=
  (isQuasiIso_iff_quasiIso _ _ _ _).mp (A.quasiIso σ)

end Fibers

/-- Let the map from the vertices of `S` to `M` be bijective. A representation is regular if for
each degree `n` the dimension of the cohomology space `H^n` of the fibre complex at the vertex over
`y` is a locally constant function of `y`. -/
def IsRegular (hS : Function.Bijective S.base) (A : Rep.{u, v} S) : Prop :=
  ∀ n : ℤ, IsLocallyConstant fun y => Module.finrank ℝ
    ((A.fiberComplex (Function.surjInv hS.2 y) (Function.surjInv_eq hS.2 y)).homology n)

/-- A representation is regular if and only if its graded bundle with the internal differential is
regular. -/
theorem hasProperty_isRegular_iff (hS : Function.Bijective S.base) (A : Rep.{u, v} S) :
    HasProperty GradedBundle.IsRegular hS A ↔ A.IsRegular hS :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => A.isDifferential_internal _ _, h⟩⟩

variable {X Y : SmoothSimplicialSet.{u} I M}

/-- The pull-back of a regular representation is regular. -/
theorem IsRegular.pullback (f : X ⟶ Y) (hX : Function.Bijective X.base)
    (hY : Function.Bijective Y.base) {A : Rep.{u, v} Y} (hA : A.IsRegular hY) :
    (pullback f A).IsRegular hX :=
  (hasProperty_isRegular_iff hX _).mp
    (HasProperty.pullback f hX hY ((hasProperty_isRegular_iff hY A).mpr hA))

/-- Theorem 8.3 for the regular representations. Let the maps from the vertices of `X` and of `Y` to
`M` be bijective, and let `f : X → Y` and `g : Y → X` be morphisms with pointed homotopies from
`g ≫ f` and from `f ≫ g` to the identities. Then the pull-back along `f` restricts to a
quasi-equivalence from the full subcategory of the regular representations of `Y` to the full
subcategory of the regular representations of `X`. One of the two conditions on the vertices follows
from the other, see `bijective_base`. -/
theorem isQuasiEquivalence_pullback_regular {f : X ⟶ Y} {g : Y ⟶ X}
    (h : PointedHomotopy (g ≫ f) (𝟙 Y)) (h' : PointedHomotopy (f ≫ g) (𝟙 X))
    (hX : Function.Bijective X.base) (hY : Function.Bijective Y.base) :
    ((pullbackFunctor f).restrict (P := IsRegular.{u, v} hY) (Q := IsRegular.{u, v} hX)
      fun _ => IsRegular.pullback f hX hY).IsQuasiEquivalence :=
  DGFunctor.isQuasiEquivalence_restrict (pullbackFunctor f) (pullbackFunctor g) (homotopyIdComp h)
    (homotopyIdComp h') _ fun _ => IsRegular.pullback g hY hX

end Rep

end GlobalResolutions
