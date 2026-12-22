module

public import Submersion.Interval.Sections
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# From local frames to relations of smooth germs

Use one product neighborhood for the entire relation. Every column of the
local frame is extended by a cutoff before taking germs. In particular the
width of the germ presentation is the local width.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Metric
open scoped ContDiff

namespace Submersion.Interval

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {q : ℕ}

theorem sum_apply (z : E) (a : Fin q → Smooth E) :
    (∑ i, a i).val z = ∑ i, (a i).val z :=
  map_sum ((Pi.evalRingHom (fun _ : E ↦ ℝ) z).comp (smoothRing E).subtype) _ _

private theorem local_section [FiniteDimensional ℝ E] {U : Set E} (h : U ∈ 𝓝 (0 : E))
    {u : E → ℝ} (s : ContDiffOn ℝ ∞ u U) : ∃ f : Smooth E, f.val =ᶠ[𝓝 0] u := by
  simpa only [comap_id] using extend_near h (p := id) contDiff_id s

theorem RelationLifting.line (lift : RelationLifting P) : (projection ℝ P).Flat := by
  rw [flat_iff_factors]
  intro q a b rel
  have input : Relation univ univ (fun _ : Fin 1 ↦ fun i ↦ (a i).val)
      (fun i ↦ (b i).val) := by
    refine ⟨fun _ i ↦ (show ContDiff ℝ ∞ (a i).val from (a i).2).contDiffOn,
      fun i ↦ (show ContDiff ℝ ∞ (b i).val from (b i).2).contDiffOn, ?_⟩
    intro z _ _
    have r := congrArg (fun f : Smooth (ℝ × P) ↦ f.val z) rel
    simp only [sum_apply] at r
    exact r
  obtain ⟨C, H, c, d, zero, eq⟩ :=
    (lift _ _ univ_nonempty isOpen_univ inferInstance isOpen_univ _ _ input).1
  refine ⟨_, fun i j ↦ ⟨C i j, contDiffOn_univ.mp (c i j)⟩,
    fun j ↦ ⟨H j, show ContDiff ℝ ∞ (H j) from
      contDiffOn_univ.mp (by simpa using d j)⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext z
    rw [sum_apply]
    exact eq z ⟨mem_univ _, mem_univ _⟩ i
  · intro j
    apply Subtype.ext
    funext x
    rw [sum_apply]
    exact zero x (mem_univ _) 0 j

variable [FiniteDimensional ℝ P]

theorem RelationLifting.germ_frame (lift : RelationLifting P)
    (a : Fin q → SmoothGerm (𝓝 (0 : ℝ))) (b : Fin q → SmoothGerm (𝓝 (0 : ℝ × P)))
    (rel : ∑ i, pointProjection ℝ P (a i) * b i = 0) :
    ∃ (C : Fin q → Fin (width q) → SmoothGerm (𝓝 (0 : ℝ)))
      (H : Fin (width q) → SmoothGerm (𝓝 (0 : ℝ × P))),
      (∀ i, b i = ∑ j, pointProjection ℝ P (C i j) * H j) ∧ ∀ j, ∑ i, a i * C i j = 0 := by
  choose u hu using fun i ↦ germ_surjective _ (a i)
  choose v hv using fun i ↦ germ_surjective _ (b i)
  have commute (f : Smooth ℝ) :
      germ (𝓝 (0 : ℝ × P)) (projection ℝ P f) = pointProjection ℝ P (germ _ f) := rfl
  have r : germ (𝓝 (0 : ℝ × P)) (∑ i, projection ℝ P (u i) * v i) = germ _ 0 := by
    simpa only [map_sum, map_mul, commute, hu, hv, map_zero] using rel
  obtain ⟨U, hU, T, hT, sub⟩ := mem_nhds_prod_iff.mp (germ_eq.mp r)
  obtain ⟨ε, he, heU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨δ, hd, hdT⟩ := Metric.mem_nhds_iff.mp hT
  have input : Relation (ball (0 : ℝ) ε) (ball (0 : P) δ)
      (fun _ : Fin 1 ↦ fun i ↦ (u i).val) (fun i ↦ (v i).val) := by
    refine ⟨fun _ i ↦ (show ContDiff ℝ ∞ (u i).val from (u i).2).contDiffOn,
      fun i ↦ (show ContDiff ℝ ∞ (v i).val from (v i).2).contDiffOn, ?_⟩
    intro z hz _
    have e := sub (show z ∈ U ×ˢ T from ⟨heU hz.1, hdT hz.2⟩)
    change (∑ i, projection ℝ P (u i) * v i).val z = 0 at e
    rw [sum_apply] at e
    exact e
  obtain ⟨V, _, op, _, h0, C, H, c, d, zero, eq⟩ :=
    (lift _ _ ⟨0, mem_ball_self he⟩ isOpen_ball (convex_ball _ _).ordConnected
      isOpen_ball _ _ input).2 0 (mem_ball_self he)
  have mem := op.mem_nhds h0
  have prod : V ×ˢ ball (0 : P) δ ∈ 𝓝 (0 : ℝ × P) :=
    (op.prod isOpen_ball).mem_nhds ⟨h0, mem_ball_self hd⟩
  choose w hw using fun i j ↦ local_section mem (c i j)
  choose k hk using fun j ↦ local_section prod (d j)
  refine ⟨fun i j ↦ germ _ (w i j), fun j ↦ germ _ (k j), ?_, ?_⟩
  · intro i
    rw [← hv i]
    simp only [← commute, ← map_mul, ← map_sum, germ_eq]
    have hbase : Tendsto Prod.fst (𝓝 (0 : ℝ × P)) (𝓝 0) := continuous_fst.continuousAt
    filter_upwards [prod, hbase.eventually (eventually_all.mpr (hw i)),
      eventually_all.mpr hk] with z hz cw kh
    rw [sum_apply]
    change (v i).val z = ∑ j, (w i j).val z.1 * (k j).val z
    simp_rw [cw, kh]
    exact eq z hz i
  · intro j
    rw [← (germ (𝓝 (0 : ℝ))).map_zero]
    simp only [← hu, ← map_mul, ← map_sum, germ_eq]
    filter_upwards [mem, eventually_all.mpr (fun i ↦ hw i j)] with x hx c'
    rw [sum_apply]
    change ∑ i, (u i).val x * (w i j).val x = 0
    simp_rw [c']
    exact zero x hx 0 j

theorem RelationLifting.point (lift : RelationLifting P) : (pointProjection ℝ P).Flat :=
  (flat_iff_factors _).mpr fun a b h ↦ ⟨_, lift.germ_frame a b h⟩

/-- Ordinary algebraic flatness of the two maps in Theorem 1. -/
def IntervalFlatness (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] : Prop :=
  (∀ (I : Set ℝ) (Y : Set P), I.Nonempty → IsOpen I → OrdConnected I → IsOpen Y →
    (productPull I Y).Flat) ∧ (pointProjection ℝ P).Flat

theorem interval_flatness_of_relations (h : RelationLifting P) : IntervalFlatness P :=
  ⟨fun _ _ ne op co yo ↦ h.flat ne op co yo, h.point⟩

end Submersion.Interval
