module

public import GlobalResolutions.BarEdgeComplex
public import GlobalResolutions.BarEdgeFamily

@[expose] public section

/-!
# Framed edges over a parameter manifold with corners

Use one extended chart for the given family. Its inverse only precomposes
the external parameter. The object cochains, including the vertex
differentials, recover their original values at the chart point.
-/

open CategoryTheory Set
open GlobalResolutions.Cohesive
open GlobalResolutions.Kernel.Twist
open scoped Matrix.Norms.Operator Manifold ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {p k l : ℕ} {n : Type*} [Fintype n] [DecidableEq n]

theorem objectCochain_family {B N : Type*}
    (obj : n → Fin (l + 1)) (path : Fin (k + 1) → Fin (l + 1))
    (f : Input k → Forms N (Matrix n n ℝ) p) (g : B → N) (y : B) (a : Fin (k + 1)) :
    objectCochain obj path (family f g) y a = objectCochain obj path f (g y) a := by
  unfold objectCochain objectFaceSeries faceSeries
  apply congrArg (_ + ·)
  apply congrArg Face.onFaces
  funext q e
  exact series_family (Fin.elim0 : Fin 0 → ℤ) (fun _ => e.pull (f (.inl a))) g y

variable {E M H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [TopologicalSpace H] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {obj : n → Fin (l + 1)} {grade : n → ℤ}
    {path : Fin (k + 1) → Fin (l + 1)} {m : Fin k → ℤ}
    {f : Input k → Forms M (Matrix n n ℝ) p} {x : M}

/-- At the specified parameter, the original edge value and the projected
forward transport act by mutually inverse maps on the vertex complexes. -/
theorem FramedAt.chart_edge_isomorphism (h : FramedAt obj grade path m f x)
    (hf : ChartSmooth I f) (hflat : FlatAt f x) (a : Fin (k + 1)) (e : Face p 1) :
    let C₀ := blockComplex (h.vertex_differential hflat a (Prism.slice 0 0 (by decide) e.simplex))
    let C₁ := blockComplex (h.vertex_differential hflat a (Prism.slice 1 0 (by decide) e.simplex))
    ∃ U, TransportOn (Icc 0 1) (e.connection (f (.inl a)) x) U ∧
      ∃ iso : C₁ ≅ C₀, QuasiIso iso.hom ∧
        ∀ (i : ℤ) (v : blockSpace obj grade (path a) i),
          (iso.hom.f i v).1 = ((objectCochain obj path f x a).val 1 e.simplex).mulVec v.val ∧
          (iso.inv.f i v).1 = (projector obj (path a) * U 1).mulVec v.val := by
  obtain ⟨V, hV, hx, hs⟩ := hf x
  let g := (extChartAt I x).symm
  let y := extChartAt I x x
  have hy : g y = x := (extChartAt I x).left_inv (mem_extChartAt_source x)
  have hy' : y ∈ (extChartAt I x).target ∩ V := ⟨mem_extChartAt_target x, hx⟩
  have hP := (uniqueDiffOn_extChartAt_target (I := I) x).inter hV
  have framed : FramedAt obj grade path m (family f g) y := by
    have hw : FramedAt obj grade path m f (g y) := hy.symm ▸ h
    exact hw
  have hz : FlatAt (family f g) y := by
    intro b d z hb
    change curvature (changeParameter g (f (.inl b))) d (y, z) = 0
    rw [curvature, changeParameter_product, changeParameter_differential]
    have he : FlatAt f (g y) := by rwa [hy]
    exact he b d z hb
  have hD := framed.edge_chain hs hP hy' hz a e
  dsimp only at hD
  rw [objectCochain_family, hy] at hD
  have hK := (hf.connection (.inl a) e x).continuousOn
  obtain ⟨U, hU⟩ := exists_transport (left_mem_Icc.mpr zero_le_one) hK
  obtain ⟨hS, hgS, hRS, hSR⟩ := h.edge_inverse a e hK hU
  have h₀ := h.vertex_differential hflat a (Prism.slice 0 0 (by decide) e.simplex)
  have h₁ := h.vertex_differential hflat a (Prism.slice 1 0 (by decide) e.simplex)
  have hR := h.objectCochain_block a 1 e.simplex
  have hgR := h.edge_degree a e
  have hSD := block_inverse_intertwines h₀.block h₁.block hRS hSR hD
  exact ⟨U, hU, blockComplexIso h₀ h₁ hR hgR hS hgS hRS hSR hD hSD,
    blockComplexMap_quasiIso h₀ h₁ hR hgR hS hgS hRS hSR hD hSD, fun _ _ => ⟨rfl, rfl⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- In a fixed graded frame the two matrices vary smoothly with the
parameter. They act on the stated vertex complexes at every point. -/
theorem ChartSmooth.edge_family (hf : ChartSmooth I f)
    (h : ∀ x, FramedAt obj grade path m f x) (hflat : ∀ x, FlatAt f x)
    (a : Fin (k + 1)) (e : Face p 1) :
    let R := fun x => (objectCochain obj path f x a).val 1 e.simplex
    ∃ U : M → ℝ → Matrix n n ℝ, (∀ x, TransportOn (Icc 0 1) (e.connection (f (.inl a)) x) (U x)) ∧
      ContMDiff I 𝓘(ℝ, Matrix n n ℝ) ∞ R ∧
      ContMDiff I 𝓘(ℝ, Matrix n n ℝ) ∞ (fun x => projector obj (path a) * U x 1) ∧
      ∀ x, let C₀ := blockComplex ((h x).vertex_differential (hflat x) a
              (Prism.slice 0 0 (by decide) e.simplex))
           let C₁ := blockComplex ((h x).vertex_differential (hflat x) a
              (Prism.slice 1 0 (by decide) e.simplex))
           ∃ iso : C₁ ≅ C₀, QuasiIso iso.hom ∧
             ∀ (i : ℤ) (v : blockSpace obj grade (path a) i),
               (iso.hom.f i v).1 = (R x).mulVec v.val ∧
               (iso.inv.f i v).1 = (projector obj (path a) * U x 1).mulVec v.val := by
  intro R
  obtain ⟨U, hU, hF, hB, _⟩ := hf.exists_smooth_transport (.inl a) e
  have hEnd : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞ (fun x : M => (x, (1 : ℝ))) :=
    contMDiff_id.prodMk contMDiff_const
  have hr (x : M) : (x, (1 : ℝ)) ∈ univ ×ˢ Icc (0 : ℝ) 1 :=
    ⟨mem_univ _, right_mem_Icc.mpr zero_le_one⟩
  refine ⟨U, hU, ?_, ?_, fun x => ?_⟩
  · have he : R = fun x => (Ring.inverse (U x 1) - 1) + projector obj (path a) := by
      funext x
      rw [← objectCochain_edge_inverse obj path f x a e
        (hf.connection (.inl a) e x).continuousOn (hU x), add_sub_cancel_left, sub_add_cancel]
    rw [he]
    exact ((hB.comp_contMDiff hEnd hr).sub contMDiff_const).add contMDiff_const
  · let L := ContinuousLinearMap.mul ℝ (Matrix n n ℝ) (projector obj (path a))
    exact L.contDiff.contMDiff.comp (hF.comp_contMDiff hEnd hr)
  · obtain ⟨Y, hY, iso, hq, acts⟩ :=
      (h x).chart_edge_isomorphism hf (hflat x) a e
    have he : Y 1 = U x 1 := (hU x).unique (convex_Icc _ _) (left_mem_Icc.mpr zero_le_one)
      hY.initial hY.equation (right_mem_Icc.mpr zero_le_one)
    rw [he] at acts
    exact ⟨iso, hq, acts⟩

end GlobalResolutions.Kernel.Bar
