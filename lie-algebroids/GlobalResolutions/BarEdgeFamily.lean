module

public import GlobalResolutions.BarCharts
public import GlobalResolutions.BarEdgeTransport
public import GlobalResolutions.ObjectMovingEdge

@[expose] public section

/-!
# Dependence of transport on parameters and both endpoints

Use the same object series on an affine subinterval for every parameter.
Reversing the subinterval recovers forward transport. In particular, any
choice of solutions is jointly smooth on the closed time interval.
-/

open Filter Set
open GlobalResolutions.Cohesive
open GlobalResolutions.Kernel.Twist
open scoped ContDiff Manifold Topology

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {E M H A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [TopologicalSpace H] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {p k : ℕ} [NormedRing A] [NormedAlgebra ℝ A]

/-- The chart in the first factor and a fixed ambient coordinate system
in the second give smoothness up to the boundary of that factor. -/
theorem Extends.contMDiffWithinAt_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : M} {t : F} {V : Set E} {T : Set F} {u : M × F → A}
    (h : Extends (((extChartAt I x).target ∩ V) ×ˢ T)
      (fun z => u ((extChartAt I x).symm z.1, z.2)))
    (hV : IsOpen V) (hx : extChartAt I x x ∈ V) (ht : t ∈ T) :
    ContMDiffWithinAt (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, A) ∞ u (univ ×ˢ T) (x, t) := by
  obtain ⟨U, g, hU, hsub, hg, he⟩ := h
  have h₁ : ContMDiffAt (I.prod 𝓘(ℝ, F)) I ∞ Prod.fst (x, t) := contMDiffAt_fst
  have hc : ContMDiffAt (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, E) ∞ (extChartAt I x ∘ Prod.fst) (x, t) :=
    contMDiffAt_extChartAt.comp _ h₁
  have h₂ : ContMDiffAt (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ Prod.snd (x, t) := contMDiffAt_snd
  have hxt : (extChartAt I x x, t) ∈ U :=
    hsub ⟨⟨mem_extChartAt_target _, hx⟩, ht⟩
  have hs := (hg.contDiffAt (hU.mem_nhds hxt)).contMDiffAt.comp (x, t) (hc.prodMk_space h₂)
  have eq (y : M × F) (hy : y.1 ∈ (extChartAt I x).source)
      (hyV : extChartAt I x y.1 ∈ V) (hyT : y.2 ∈ T) : u y = g (extChartAt I x y.1, y.2) := by
    have hmem : (extChartAt I x y.1, y.2) ∈ ((extChartAt I x).target ∩ V) ×ˢ T :=
      ⟨⟨(extChartAt I x).map_source hy, hyV⟩, hyT⟩
    simpa only [(extChartAt I x).left_inv hy] using he hmem
  refine hs.contMDiffWithinAt.congr_of_eventuallyEq ?_ (eq _ (mem_extChartAt_source x) hx ht)
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [h₁.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) x),
    hc.continuousAt.preimage_mem_nhds (hV.mem_nhds hx)] with y hy hyV hyT
  exact eq y hy hyV hyT.2

variable {f : Input k → Forms M A p}

/-- Contraction on an edge fixes the parameter and uses the actual
affine tangent of the chosen face. -/
theorem ChartSmooth.connection (hf : Bar.ChartSmooth I f) (i : Input k) (e : Face p 1) (x : M) :
    ContDiffOn ℝ ∞ (e.connection (f i) x) (Icc 0 1) := by
  obtain ⟨V, _, hx, hs⟩ := hf x
  have h : ContDiffOn ℝ ∞ (e.connection (f i)
        ((extChartAt I x).symm (extChartAt I x x))) (Icc 0 1) :=
    (hs i).connection ⟨mem_extChartAt_target _, hx⟩ e
  rwa [(extChartAt I x).left_inv (mem_extChartAt_source x)] at h

variable [FiniteDimensional ℝ E] [CompleteSpace A]

/-- Joint smooth extension of relative transport, for every choice of
solutions of the given connection, through both ends and the diagonal. -/
theorem SmoothForms.extends_transport {P : Set E} {g : Forms E A p}
    (hg : SmoothForms P g) (e : Face p 1) {U : E → ℝ → A}
    (hU : ∀ x ∈ P, TransportOn (Icc 0 1) (e.connection g x) (U x)) :
    Extends (P ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
      (fun z => U z.1 z.2.1 * Ring.inverse (U z.1 z.2.2)) := by
  let f : Components (Input 0) E A 0 := fun _ => e.pull g
  let m : Fin 0 → ℤ := Fin.elim0
  have hs : SmoothPositive P f := smooth_positive fun _ => hg.pull e
  have h : Extends (P ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
      (fun z => objectValue m (subinterval f z.2.1 z.2.2) z.1) :=
    extend_object_subinterval m f hs
  refine h.congr fun z hz => ?_
  exact objectValue_subinterval m f z.1 (hg.connection hz.1 e).continuousOn
    (hU z.1 hz.1) hz.2.1 hz.2.2

theorem ChartSmooth.relative_transport (hf : Bar.ChartSmooth I f) (i : Input k)
    (e : Face p 1) {U : M → ℝ → A}
    (hU : ∀ x, TransportOn (Icc 0 1) (e.connection (f i) x) (U x)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, A) ∞
      (fun z : M × ℝ × ℝ => U z.1 z.2.1 * Ring.inverse (U z.1 z.2.2))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by
  rintro ⟨x, t⟩ ht
  obtain ⟨V, hV, hx, hs⟩ := hf x
  have htU := (hs i).extends_transport e (U := U ∘ (extChartAt I x).symm)
    (fun z _ => hU ((extChartAt I x).symm z))
  exact Extends.contMDiffWithinAt_prod htU hV hx ht.2

/-- Forward transport and its inverse are jointly smooth in the
external parameter and time, up to both endpoints of the edge. -/
theorem ChartSmooth.exists_smooth_transport (hf : Bar.ChartSmooth I f) (i : Input k)
    (e : Face p 1) :
    ∃ U : M → ℝ → A, (∀ x, TransportOn (Icc 0 1) (e.connection (f i) x) (U x)) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, A) ∞
        (fun z : M × ℝ => U z.1 z.2) (univ ×ˢ Icc (0 : ℝ) 1) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, A) ∞
        (fun z : M × ℝ => Ring.inverse (U z.1 z.2)) (univ ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ x, objectValue (Fin.elim0 : Fin 0 → ℤ) (fun _ => e.pull (f i)) x =
        Ring.inverse (U x 1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  choose U hU using fun x => exists_transport h0 (hf.connection i e x).continuousOn
  have hr := hf.relative_transport i e hU
  refine ⟨U, hU, ?_, ?_, fun x =>
    objectValue_edge_inverse _ _ _ (hf.connection i e x).continuousOn (hU x)⟩
  · have hs : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ × ℝ)) ∞
        (fun z : M × ℝ => (z.1, z.2, (0 : ℝ))) :=
      contMDiff_fst.prodMk (contMDiff_snd.prodMk_space contMDiff_const)
    refine (hr.comp (s := univ ×ˢ Icc (0 : ℝ) 1) hs.contMDiffOn
      (fun _ hz => ⟨hz.1, hz.2, h0⟩)).congr ?_
    intro z _
    simp [(hU z.1).initial]
  · have hs : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ × ℝ)) ∞
        (fun z : M × ℝ => (z.1, (0 : ℝ), z.2)) :=
      contMDiff_fst.prodMk (contMDiff_const.prodMk_space contMDiff_snd)
    refine (hr.comp (s := univ ×ˢ Icc (0 : ℝ) 1) hs.contMDiffOn
      (fun _ hz => ⟨hz.1, h0, hz.2⟩)).congr ?_
    intro z _
    simp [(hU z.1).initial]

end GlobalResolutions.Kernel.Bar
