module

public import HomDescent.VectorTower

/-!
# Smooth Hom in compatible generator coordinates

Reconstruct the value of a smooth map on each generator from its Banach
values. In a fixed degree the signed generator extension gives the module
map. For total cochains, injectivity follows by testing the full operator
on projected module vectors.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FreeTower

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {Obj : Type*} {S : HomCoordinates Obj D}
  {W : FreeTower} {U V : Obj}

/-- The free smooth source and the inverse system of target vectors.
The topology on smooth Hom is induced by the Banach block readings. -/
structure SmoothModel (P : VectorTower W S U V) where
  source : Curved.SmoothGeneratorData W.G.B (S.conn U) (S.conn V)
  insert : source.insert = P.gen
  fiber : source.fiber = W.G.inputDegree
  embedding : Topology.IsEmbedding (fun y n ↦ P.value n y)
  realize : ∀ y : ∀ n, (W.G.tensor n).X,
    (∀ n, (W.G.tensor (n + 1)).map (W.G.tensor n) (W.G.p n) (y (n + 1)) = y n) →
    ∃ z, ∀ n, P.value n z = y n
  reflect : ∀ (d : ℤ) y, (∀ n, P.value n y ∈ (W.G.tensor n).piece
    (fun a c ↦ ∃ q k, a ∈ W.G.formDegree n q ∧ c ∈ W.G.outputDegree k ∧ q + k = d)) →
    y ∈ (S.conn V).grade d
  topology : Topology.IsInducing (fun f n ↦ P.block n f)

namespace SmoothModel

variable {P : VectorTower W S U V} (H : SmoothModel P)

include H in
theorem read_injective : Function.Injective P.read := by
  intro x y h
  apply S.faithful U V
  apply ContinuousLinearMap.ext
  intro z
  apply H.embedding.injective
  funext n
  have hb := congrArg (fun u ↦ W.operator n (W.tower.eval n u) ((P.src n).vector z)) h
  change W.operator n (P.block n x) ((P.src n).vector z) =
    W.operator n (P.block n y) ((P.src n).vector z) at hb
  rw [P.operator_block, P.operator_block] at hb
  exact congrArg (W.X.out n).symm hb

include H in
/-- Reconstruct one continuous map on the Banach fiber by taking its values
in the given smooth target. No continuity of an inverse Hom map is assumed. -/
theorem on_generators (y : W.tower.limit) :
    ∃ g : W.G.B →L[ℂ] S.Space V, ∀ n b,
      P.value n (g b) = W.G.op n (W.tower.eval n y) b := by
  have step (b : W.G.B) (n : ℕ) :
      (W.G.tensor (n + 1)).map (W.G.tensor n) (W.G.p n)
        (W.G.op (n + 1) (W.tower.eval (n + 1) y) b) = W.G.op n (W.tower.eval n y) b := by
    have h := W.G.transition n (W.tower.eval (n + 1) y)
    rw [W.tower.eval_step] at h
    exact (DFunLike.congr_fun h b).symm
  choose g hg using fun b ↦ H.realize (fun n ↦ W.G.op n (W.tower.eval n y) b) (step b)
  let f : W.G.B →ₗ[ℂ] S.Space V :=
    { toFun := g
      map_add' := by
        intro x z
        apply H.embedding.injective
        funext n
        change P.value n (g (x + z)) = P.value n (g x + g z)
        rw [hg, map_add, map_add, hg, hg]
      map_smul' := by
        intro c x
        apply H.embedding.injective
        funext n
        change P.value n (g (c • x)) = P.value n (c • g x)
        rw [hg, map_smul, map_smul, hg] }
  have cont : Continuous f := by
    apply H.embedding.isInducing.continuous_iff.mpr
    refine continuous_pi fun n ↦ ?_
    change Continuous fun b ↦ P.value n (g b)
    simp_rw [hg]
    exact (W.G.op n (W.tower.eval n y)).continuous
  exact ⟨⟨f, cont⟩, fun n b ↦ hg b n⟩

include H in
theorem onto (d : ℤ) (y : W.tower.limit) (hy : y ∈ W.tower.limitC.grade d) :
    ∃ f, f ∈ (S.cochain U V).grade d ∧ P.read f = y := by
  let _ : T2Space (S.Space V) :=
    T2Space.of_injective_continuous H.embedding.injective H.embedding.continuous
  obtain ⟨g, hg⟩ := H.on_generators y
  have gd : g ∈ H.source.maps d := by
    intro k b hb
    rw [H.fiber] at hb
    apply H.reflect
    intro n
    rw [hg]
    exact (W.G.grade n d _).mp (W.tower.mem_limitGrade.mp hy n) k b hb
  let F := (H.source.equiv d).symm ⟨g, gd⟩
  have fg (b : W.G.B) : F.val (P.gen b) = g b := by
    have h : (H.source.equiv d F).val = g :=
      congrArg Subtype.val ((H.source.equiv d).apply_symm_apply ⟨g, gd⟩)
    rw [← H.insert]
    exact DFunLike.congr_fun h b
  have mem : F.val ∈ ((S.cochain U V).grade d).map (S.eval U V) := by
    rw [S.grade_range]
    exact F.property
  obtain ⟨f, hf, eq⟩ := mem
  refine ⟨f, hf, W.tower.ext_limit fun n ↦ ?_⟩
  apply (W.G.op n).injective
  apply ContinuousLinearMap.ext
  intro b
  rw [P.eval_read, P.op_block, eq, fg, hg]

/-- The smooth generator coordinates identify the cochain space homeomorphically
with the full inverse limit, with its coordinate topology. -/
def chart : CochainChart (S.cochain U V) W.tower.limitC :=
  CochainChart.ofGrades _ _ P.read H.read_injective P.read_grade H.onto
    W.L.differential.limit_spans P.read_chain
    (Topology.IsInducing.subtypeVal.of_comp_iff.mp H.topology)

end SmoothModel
end HomDescent.FreeTower
