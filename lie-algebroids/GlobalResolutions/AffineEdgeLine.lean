module

public import GlobalResolutions.AffineManifold
public import GlobalResolutions.AffineRootEdge

@[expose] public section

/-!
# Affine one-forms on oriented segments

Restrict an ambient form to a segment with its actual velocity. A joint
smooth extension near a closed simplex gives one through both endpoints
of the unit interval, also when the endpoints coincide.
-/

open Set
open scoped ContDiff Manifold
open GlobalResolutions.Kernel GlobalResolutions.Kernel.Bar

noncomputable section

namespace GlobalResolutions.Affine

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def edgePoint (p q : V) (t : ℝ) : V := p + t • (q - p)

@[simp] theorem edgePoint_zero (p q : V) : edgePoint p q 0 = p := by
  simp [edgePoint]

@[simp] theorem edgePoint_one (p q : V) : edgePoint p q 1 = q := by
  simp [edgePoint]

theorem edgePoint_deriv (p q : V) (t : ℝ) : HasDerivAt (edgePoint p q) (q - p) t := by
  unfold edgePoint
  simpa using ((hasDerivAt_id' t).smul_const (q - p)).const_add p

theorem edgePoint_smooth (p q : V) : ContDiff ℝ ∞ (edgePoint p q) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

def edgeForm (p q : V) (a : OneForm V) : OneForm ℝ :=
  fun t => (a (edgePoint p q t)).comp (ContinuousLinearMap.toSpanSingleton ℝ (q - p))

@[simp] theorem edgeForm_one (p q : V) (a : OneForm V) (t : ℝ) :
    edgeForm p q a t 1 = a (edgePoint p q t) (q - p) := by
  simp [edgeForm]

/-- The segment formula uses the vertex order of the bar face. -/
theorem edgeForm_face {n : ℕ} (e : Face n 1) (a : OneForm (Times n)) (z v : Times 1) :
    edgeForm (vertex (e.vertices 0)) (vertex (e.vertices 1)) a (z 0) (v 0) =
      a (e.map z) (e.linear v) := by
  rw [edge_linear, edge_affine]
  rfl

variable {S : Set V} {p q : V}

theorem edgePoint_mapsTo (cv : Convex ℝ S) (hp : p ∈ S) (hq : q ∈ S) :
    MapsTo (edgePoint p q) (Icc 0 1) S :=
  fun _ ht => cv.add_smul_sub_mem hp hq ht

private theorem extends_precomp_line {D W : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set D} {T : Set W} {j : D → W} {a : W → V →L[ℝ] ℝ}
    (ha : Extends T a) (hj : ContDiff ℝ ∞ j) (hm : MapsTo j U T) (v : V) :
    Extends U (fun t => (a (j t)).comp (ContinuousLinearMap.toSpanSingleton ℝ v)) := by
  obtain ⟨O, f, hO, inc, hf, he⟩ := ha
  refine ⟨j ⁻¹' O, fun t => (f (j t)).comp (ContinuousLinearMap.toSpanSingleton ℝ v),
    hO.preimage hj.continuous, fun _ ht => inc (hm ht), ?_, ?_⟩
  · exact (hf.comp hj.contDiffOn (mapsTo_preimage _ _)).clm_comp contDiffOn_const
  · intro t ht
    simp only [he (hm ht)]

theorem edgeForm_extends {a : OneForm V} (cv : Convex ℝ S)
    (hp : p ∈ S) (hq : q ∈ S) (ha : Extends S a) :
    Extends (Icc 0 1) (edgeForm p q a) :=
  extends_precomp_line ha (edgePoint_smooth p q) (edgePoint_mapsTo cv hp hq) (q - p)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Evaluation at any fixed point, including a boundary point. -/
theorem SmoothFamily.eval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M × V → F} (hf : SmoothFamily E S f) (hp : p ∈ S) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (fun r => f (r, p)) := by
  let j := fun r : M => (r, p)
  have hj : ContMDiff 𝓘(ℝ, E) ((𝓘(ℝ, E)).prod 𝓘(ℝ, V)) ∞ j :=
    contMDiff_id.prodMk contMDiff_const
  intro r
  obtain ⟨O, g, hO, h, hg, he⟩ := hf (j r) hp
  apply ((hg.contMDiffAt (hO.mem_nhds h)).comp r (hj r)).congr_of_eventuallyEq
  filter_upwards [hj.continuous.continuousAt (hO.mem_nhds h)] with t ht
  exact he ⟨⟨mem_univ _, hp⟩, ht⟩

theorem edgeForm_smooth [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    [IsManifold 𝓘(ℝ, E) ∞ M] {a : M × V → V →L[ℝ] ℝ}
    (cv : Convex ℝ S) (hp : p ∈ S) (hq : q ∈ S) (ha : SmoothFamily E S a) :
    SmoothFamily E (Icc 0 1)
      (fun z : M × ℝ => edgeForm p q (a.curry z.1) z.2) := by
  apply smoothFamily_of_charts
  intro c
  let j := fun z : E × ℝ => (z.1, edgePoint p q z.2)
  have hj : ContDiff ℝ ∞ j := contDiff_fst.prodMk ((edgePoint_smooth p q).comp contDiff_snd)
  exact extends_precomp_line (U := (chartAt E c).target ×ˢ Icc 0 1)
    (smoothFamily_iff_charts.mp ha c) hj
    (fun _ hz => ⟨hz.1, edgePoint_mapsTo cv hp hq hz.2⟩) (q - p)

end GlobalResolutions.Affine
