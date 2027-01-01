module

public import Resolution.Bundle.Fibres
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Gluing of functions and sections over the total space of a vector bundle

Let a function or a section be given on every fibre of a vector bundle. If in every chart of the
bundle these data come from one smooth function or one smooth section, then they define a smooth
function or a smooth section over the total space.
-/

@[expose] public section

noncomputable section

open Bundle MvPolynomial TopologicalSpace
open scoped ContDiff Manifold Matrix

namespace Resolution

/-! ### Maps to the exterior algebra with smooth components -/

section Components

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]
  {H M K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [TopologicalSpace H]
  {I : ModelWithCorners ℝ K H} [TopologicalSpace M] [ChartedSpace H M] {x : M}

/-- A map from a manifold to the exterior algebra of a finite-dimensional space has smooth
components at the point `x`. -/
def SmoothComponentsAt (I : ModelWithCorners ℝ K H) (a : M → ExteriorAlgebra ℝ F) (x : M) : Prop :=
  ∀ ℓ : Module.Dual ℝ (ExteriorAlgebra ℝ F), ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ ℓ (a y)) x

theorem smoothComponentsAt_const (a : ExteriorAlgebra ℝ F) :
    SmoothComponentsAt I (fun _ : M ↦ a) x := fun _ ↦ contMDiffAt_const

theorem SmoothComponentsAt.congr {a b : M → ExteriorAlgebra ℝ F} (ha : SmoothComponentsAt I a x)
    (h : ∀ᶠ y in nhds x, b y = a y) : SmoothComponentsAt I b x := fun ℓ ↦
  (ha ℓ).congr_of_eventuallyEq (h.mono fun _ hy ↦ congrArg ℓ hy)

variable [FiniteDimensional ℝ F]

theorem SmoothComponentsAt.mul {a b : M → ExteriorAlgebra ℝ F} (ha : SmoothComponentsAt I a x)
    (hb : SmoothComponentsAt I b x) : SmoothComponentsAt I (fun y ↦ a y * b y) x := by
  intro ℓ
  let β := Module.finBasis ℝ (ExteriorAlgebra ℝ F)
  have (y : M) : ℓ (a y * b y) =
      ∑ i, ∑ j, β.coord i (a y) * β.coord j (b y) * ℓ (β i * β j) := by
    conv_lhs => rw [← β.sum_repr (a y), ← β.sum_repr (b y)]
    simp only [Finset.sum_mul_sum, map_sum, smul_mul_smul_comm, map_smul, smul_eq_mul,
      Module.Basis.coord_apply]
  simp only [this]
  exact ContMDiffAt.sum fun i _ ↦ ContMDiffAt.sum fun j _ ↦
    ((ha (β.coord i)).mul (hb (β.coord j))).mul contMDiffAt_const

theorem SmoothComponentsAt.ι {u : M → F} (hu : ContMDiffAt I 𝓘(ℝ, F) ∞ u x) :
    SmoothComponentsAt I (fun y ↦ ExteriorAlgebra.ι ℝ (u y)) x := fun ℓ ↦
  ((ℓ ∘ₗ ExteriorAlgebra.ι ℝ).toContinuousLinearMap.contMDiff.contMDiffAt).comp x hu

/-- The product of smooth vector-valued functions has smooth components. -/
theorem SmoothComponentsAt.ιMulti {k : ℕ} {u : Fin k → M → F}
    (hu : ∀ i, ContMDiffAt I 𝓘(ℝ, F) ∞ (u i) x) :
    SmoothComponentsAt I (fun y ↦ ExteriorAlgebra.ιMulti ℝ k fun i ↦ u i y) x := by
  induction k with
  | zero =>
    simp only [ExteriorAlgebra.ιMulti_zero_apply]
    exact smoothComponentsAt_const 1
  | succ k ih =>
    simp only [ExteriorAlgebra.ιMulti_succ_apply]
    exact (SmoothComponentsAt.ι (hu 0)).mul (ih fun i ↦ hu i.succ)

/-- The image of a map with smooth components under a smooth family of linear maps has smooth
components. -/
theorem SmoothComponentsAt.map {a : M → ExteriorAlgebra ℝ F} (ha : SmoothComponentsAt I a x)
    [FiniteDimensional ℝ G] {T : M → F →L[ℝ] G} (hT : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] G) ∞ T x) :
    SmoothComponentsAt I (fun y ↦ ExteriorAlgebra.map (T y : F →ₗ[ℝ] G) (a y)) x := by
  have const (c : ExteriorAlgebra ℝ F) :
      SmoothComponentsAt I (fun y ↦ ExteriorAlgebra.map (T y : F →ₗ[ℝ] G) c) x := by
    induction c using ExteriorAlgebra.induction with
    | algebraMap r =>
      simp only [AlgHom.commutes]
      exact smoothComponentsAt_const _
    | ι v =>
      simp only [ExteriorAlgebra.map_apply_ι]
      exact SmoothComponentsAt.ι (hT.clm_apply contMDiffAt_const)
    | mul b c hb hc =>
      simp only [map_mul]
      exact hb.mul hc
    | add b c hb hc =>
      intro ℓ
      simp only [map_add]
      exact (hb ℓ).add (hc ℓ)
  intro ℓ
  let β := Module.finBasis ℝ (ExteriorAlgebra ℝ F)
  have (y : M) : ℓ (ExteriorAlgebra.map (T y : F →ₗ[ℝ] G) (a y)) =
      ∑ i, β.coord i (a y) * ℓ (ExteriorAlgebra.map (T y : F →ₗ[ℝ] G) (β i)) := by
    conv_lhs => rw [← β.sum_repr (a y)]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  simp only [this]
  exact ContMDiffAt.sum fun i _ ↦ (ha (β.coord i)).mul (const (β i) ℓ)

end Components

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type} [TopologicalSpace S]
  [ChartedSpace E S] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {W : S → Type}
  [∀ s, AddCommGroup (W s)] [∀ s, Module ℝ (W s)] [∀ s, TopologicalSpace (W s)]
  [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]

theorem smoothExterior_iff {a : ∀ x : TotalSpace F W, ExteriorAlgebra ℝ (W x.proj)} :
    SmoothExterior E a ↔ ∀ (e : Trivialization F (π F W)) [MemTrivializationAtlas e],
      ∀ x ∈ e.source, SmoothComponentsAt (𝓘(ℝ, E).prod 𝓘(ℝ, F))
        (fun y ↦ ExteriorAlgebra.map (e.linearMapAt ℝ y.proj) (a y)) x :=
  ⟨fun h e _ _ hx ℓ ↦ (h e ℓ).contMDiffAt (e.open_source.mem_nhds hx),
    fun h e _ ℓ _ hx ↦ (h e _ hx ℓ).contMDiffWithinAt⟩

variable [FiniteDimensional ℝ F]

/-- It is sufficient to check the smoothness of a section near a point in one trivialization. -/
theorem smoothComponentsAt_of_trivialization [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)]
    {a : ∀ x : TotalSpace F W, ExteriorAlgebra ℝ (W x.proj)} {e e' : Trivialization F (π F W)}
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] {x : TotalSpace F W} (hx : x ∈ e.source)
    (hx' : x ∈ e'.source)
    (h : SmoothComponentsAt (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (fun y ↦ ExteriorAlgebra.map (e.linearMapAt ℝ y.proj) (a y)) x) :
    SmoothComponentsAt (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (fun y ↦ ExteriorAlgebra.map (e'.linearMapAt ℝ y.proj) (a y)) x := by
  have change : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, F →L[ℝ] F) ∞
      (fun y : TotalSpace F W ↦ (e.coordChangeL ℝ e' y.proj : F →L[ℝ] F)) x :=
    (contMDiffAt_coordChangeL (e.mem_source.mp hx) (e'.mem_source.mp hx')).comp x
      (Bundle.contMDiff_proj W).contMDiffAt
  refine (h.map change).congr ?_
  filter_upwards [e.open_source.mem_nhds hx, e'.open_source.mem_nhds hx'] with y hy hy'
  have : (e'.linearMapAt ℝ y.proj) =
      ((e.coordChangeL ℝ e' y.proj : F →L[ℝ] F) : F →ₗ[ℝ] F) ∘ₗ e.linearMapAt ℝ y.proj := by
    refine LinearMap.ext fun w ↦ ?_
    change _ = e.coordChangeL ℝ e' y.proj (e.linearMapAt ℝ y.proj w)
    rw [e.coordChangeL_apply e' ⟨e.mem_source.mp hy, e'.mem_source.mp hy'⟩,
      e.coe_linearMapAt_of_mem (e.mem_source.mp hy),
      e'.coe_linearMapAt_of_mem (e'.mem_source.mp hy')]
    exact congrArg (fun z ↦ (e' ⟨y.proj, z⟩).2)
      (e.symm_apply_apply_mk (e.mem_source.mp hy) w).symm
  rw [this, ← ExteriorAlgebra.map_comp_map]
  rfl

/-! ### Charts of the total space -/

theorem linearMapAt_coframeMap {e : Trivialization F (π F W)} [MemTrivializationAtlas e] {s : S}
    (hs : s ∈ e.baseSet) (y : Coord (Module.finrank ℝ F)) :
    e.linearMapAt ℝ s (coframeMap e s y) = (modelCoordinates F).symm y :=
  e.linearMapAt_symmₗ hs _

section Charts

variable [IsManifold 𝓘(ℝ, E) ∞ S]

variable (E F W) in
/-- The chart of the total space over the preferred chart of the base at `s`, with the frame of the
preferred trivialization at `s`. -/
def Parametrization.chart (s : S) : Parametrization E F W E where
  triv := trivializationAt F W s
  domain := ⟨(chartAt E s).target ∩ (chartAt E s).symm ⁻¹' (trivializationAt F W s).baseSet,
    (chartAt E s).isOpen_inter_preimage_symm (trivializationAt F W s).open_baseSet⟩
  base := (chartAt E s).symm
  smooth := contMDiffOn_chart_symm.mono fun _ h ↦ h.1
  maps _ h := h.2

variable (E F W) in
/-- The part of the base that is covered by the chart at `s`. -/
def chartDomain (s : S) : Opens S :=
  ⟨(chartAt E s).source ∩ (trivializationAt F W s).baseSet,
    (chartAt E s).open_source.inter (trivializationAt F W s).open_baseSet⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [∀ s, AddCommGroup (W s)] [∀ s, Module ℝ (W s)]
  [VectorBundle ℝ F W] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ S] in
theorem mem_chartDomain (s : S) : s ∈ chartDomain E F W s :=
  ⟨mem_chart_source E s, mem_baseSet_trivializationAt F W s⟩

variable (E) in
/-- The coordinates of a point of the total space in the chart at `s`. -/
def chartCoordinates (s : S) (x : TotalSpace F W) : E × Coord (Module.finrank ℝ F) :=
  (chartAt E s x.proj, modelCoordinates F (trivializationAt F W s x).2)

omit [∀ s, AddCommGroup (W s)] [∀ s, Module ℝ (W s)] [VectorBundle ℝ F W] in
theorem chartCoordinates_mem {s : S} {x : TotalSpace F W} (hx : x.proj ∈ chartDomain E F W s) :
    chartCoordinates E s x ∈
      tube (Parametrization.chart E F W s).domain (Module.finrank ℝ F) := by
  refine ⟨(chartAt E s).map_source hx.1, ?_⟩
  change (chartAt E s).symm (chartAt E s x.proj) ∈ (trivializationAt F W s).baseSet
  rw [(chartAt E s).left_inv hx.1]
  exact hx.2

theorem point_chartCoordinates {s : S} {x : TotalSpace F W} (hx : x.proj ∈ chartDomain E F W s) :
    (Parametrization.chart E F W s).point (chartCoordinates E s x) = x := by
  have base : (chartAt E s).symm (chartAt E s x.proj) = x.proj := (chartAt E s).left_inv hx.1
  have value : coframeMap (trivializationAt F W s) x.proj
      (modelCoordinates F (trivializationAt F W s x).2) = x.2 :=
    (congrArg _ (frameMap_apply hx.2 x.2).symm).trans (coframeMap_frameMap hx.2 x.2)
  have (t : S) (ht : t = x.proj) : (⟨t, coframeMap (trivializationAt F W s) t
      (modelCoordinates F (trivializationAt F W s x).2)⟩ : TotalSpace F W) = x := by
    subst ht
    exact congrArg (TotalSpace.mk _) value
  exact this _ base

variable [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)]

/-- A function on the total space is smooth at the points of a chart if it is smooth in the chart.
-/
theorem contMDiffAt_of_chart {h : TotalSpace F W → ℝ} {s : S}
    {f : smoothOn (tube (Parametrization.chart E F W s).domain (Module.finrank ℝ F))}
    (hf : ∀ p, f.1 p = h ((Parametrization.chart E F W s).point p)) {x : TotalSpace F W}
    (hx : x.proj ∈ chartDomain E F W s) :
    ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞ h x := by
  have base : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, E) ∞
      (fun y : TotalSpace F W ↦ chartAt E s y.proj) x :=
    (contMDiffOn_chart.contMDiffAt ((chartAt E s).open_source.mem_nhds hx.1)).comp x
      (Bundle.contMDiff_proj W).contMDiffAt
  have triv : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (trivializationAt F W s) x :=
    (trivializationAt F W s).contMDiffOn.contMDiffAt ((trivializationAt F W s).open_source.mem_nhds
      ((trivializationAt F W s).mem_source.mpr hx.2))
  have fibre : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, Coord (Module.finrank ℝ F)) ∞
      (fun y : TotalSpace F W ↦ modelCoordinates F (trivializationAt F W s y).2) x :=
    (modelCoordinates F).contDiff.contMDiff.contMDiffAt.comp x (contMDiffAt_snd.comp x triv)
  have chart : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, E × Coord (Module.finrank ℝ F)) ∞
      (chartCoordinates E s : TotalSpace F W → _) x := base.prodMk_space fibre
  have mem := chartCoordinates_mem hx
  have outer : ContMDiffAt 𝓘(ℝ, E × Coord (Module.finrank ℝ F)) 𝓘(ℝ, ℝ) ∞ (extend f.1)
      (chartCoordinates E s x) :=
    ((contDiffOn_extend f).contDiffAt ((tube _ _).isOpen.mem_nhds mem)).contMDiffAt
  refine (outer.comp x chart).congr_of_eventuallyEq ?_
  filter_upwards [(FiberBundle.continuous_proj F W).continuousAt
    ((chartDomain E F W s).isOpen.mem_nhds hx)] with y hy
  refine Eq.trans ?_ (extend_of_mem f.1 (chartCoordinates_mem hy)).symm
  rw [hf, point_chartCoordinates hy]

/-- A section over the total space is smooth at the points of a chart if in the chart it has the
values of an exterior element over the smooth functions. -/
theorem smoothComponentsAt_of_chart {a : ∀ x : TotalSpace F W, ExteriorAlgebra ℝ (W x.proj)} {s : S}
    {b : ExteriorAlgebra
      (smoothOn (tube (Parametrization.chart E F W s).domain (Module.finrank ℝ F)))
      (Fin (Module.finrank ℝ F) →
        smoothOn (tube (Parametrization.chart E F W s).domain (Module.finrank ℝ F)))}
    (hb : ∀ p : tube (Parametrization.chart E F W s).domain (Module.finrank ℝ F),
      a ((Parametrization.chart E F W s).point p) = ExteriorAlgebra.map
        (coframeMap (trivializationAt F W s) ((Parametrization.chart E F W s).base p.1.1))
          (exteriorAt p b)) {x : TotalSpace F W} (hx : x.proj ∈ chartDomain E F W s) :
    SmoothComponentsAt (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (fun y ↦ ExteriorAlgebra.map ((trivializationAt F W s).linearMapAt ℝ y.proj) (a y)) x := by
  intro ℓ
  let κ := Parametrization.chart E F W s
  refine contMDiffAt_of_chart (f := ⟨_, smooth_exteriorAt b (ℓ ∘ₗ
    (ExteriorAlgebra.map (modelCoordinates F).symm.toLinearMap).toLinearMap)⟩)
    (fun p ↦ congrArg ℓ ?_) hx
  have comp : (trivializationAt F W s).linearMapAt ℝ (κ.base p.1.1) ∘ₗ
      coframeMap (trivializationAt F W s) (κ.base p.1.1) = (modelCoordinates F).symm.toLinearMap :=
    LinearMap.ext (linearMapAt_coframeMap (κ.maps _ (tube_fst_mem p)))
  change _ = ExteriorAlgebra.map ((trivializationAt F W s).linearMapAt ℝ (κ.base p.1.1))
    (a (κ.point p))
  rw [hb, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, comp]
  rfl

/-! ### Gluing -/

/-- Functions on the fibres that are given by smooth functions in the charts define a smooth
function on the total space. -/
theorem exists_toFibre_eq {f : S → smoothOn (fibreTube (Module.finrank ℝ F))}
    (H : ∀ s, ∃ g, ∀ z (hz : z ∈ (Parametrization.chart E F W s).domain),
      (Parametrization.chart E F W s).restrictFun hz g =
        f ((Parametrization.chart E F W s).base z)) :
    ∃ h : TotalFunction E F W, ∀ s, toFibre E F W s h = f s := by
  refine ⟨⟨fun x ↦ (f x.proj).1 (fibrePoint x), fun x ↦ ?_⟩,
    fun s ↦ Subtype.ext (funext fun p ↦ ?_)⟩
  · obtain ⟨g, hg⟩ := H x.proj
    refine contMDiffAt_of_chart (f := g) (fun p ↦ ?_) (mem_chartDomain x.proj)
    refine Eq.trans ?_ (congrFun (congrArg Subtype.val (hg p.1.1 (tube_fst_mem p))) _)
    rw [Parametrization.restrictFun_apply, Parametrization.fibreMap_fibrePoint]
  · exact congrArg (f s).1 (fibrePoint_vectorOf s p)

/-- Sections over the fibres that are given by smooth sections in the charts define a smooth section
over the total space. -/
theorem exists_toFibreSection_eq
    {f : S → exteriorTail (smoothOn (fibreTube (Module.finrank ℝ F))) (Module.finrank ℝ F)}
    (H : ∀ s, ∃ b, ∀ z (hz : z ∈ (Parametrization.chart E F W s).domain),
      tailMap ((Parametrization.chart E F W s).restrictVector hz) b =
        f ((Parametrization.chart E F W s).base z)) :
    ∃ a : exteriorSections E F W, ∀ s, toFibreSection E F W s a = f s := by
  let a (x : TotalSpace F W) : ExteriorAlgebra ℝ (W x.proj) :=
    ExteriorAlgebra.map (coframeMap (trivializationAt F W x.proj) x.proj)
      (exteriorAt (fibrePoint x) (f x.proj).1)
  have mem (x) : a x ∈ ⨆ i : ℕ, ⋀[ℝ]^(i + 2) (W x.proj) :=
    map_mem_iSup _ (tailAt (fibrePoint x) (f x.proj)).2
  have smooth : SmoothExterior E a := smoothExterior_iff.mpr fun e _ x hx ↦ by
    have hx₀ : x ∈ (trivializationAt F W x.proj).source :=
      (trivializationAt F W x.proj).mem_source.mpr (mem_baseSet_trivializationAt F W x.proj)
    obtain ⟨b, hb⟩ := H x.proj
    refine smoothComponentsAt_of_trivialization (e := trivializationAt F W x.proj) hx₀ hx
      (smoothComponentsAt_of_chart (b := b.1) (fun p ↦ ?_) (mem_chartDomain x.proj))
    let κ := Parametrization.chart E F W x.proj
    -- the value of the section at the point with the coordinates `p`
    change ExteriorAlgebra.map (coframeMap (trivializationAt F W (κ.base p.1.1)) (κ.base p.1.1))
      (exteriorAt (fibrePoint (κ.point p)) (f (κ.base p.1.1)).1) = _
    rw [← hb p.1.1 (tube_fst_mem p), coe_tailMap, Parametrization.exteriorAt_restrictVector,
      Parametrization.fibreMap_fibrePoint,
      map_coframeMap_frameMap (mem_baseSet_trivializationAt F W (κ.base p.1.1))]
    rfl
  refine ⟨⟨a, mem, smooth⟩, fun s ↦ Subtype.ext (exteriorAt_ext fun p ↦ ?_)⟩
  rw [exteriorAt_toFibreSection]
  refine (map_frameMap_coframeMap (mem_baseSet_trivializationAt F W s) _).trans ?_
  exact congrArg (exteriorAt · (f s).1) (fibrePoint_vectorOf s p)

end Charts

end Resolution
