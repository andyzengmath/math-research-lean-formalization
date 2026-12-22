module

public import HomDescent.FreeTower

/-!
# A Banach level in generator coordinates

Identify the two modules with the source and target at the chosen level.
Conjugating a continuous operator gives its generator reading. The signed
Hom conditions identify its degree, and the two connection identities
identify its differential. The chart uses the topology of this reading.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FreeTower

variable {K : Type*} [Ring K] [Algebra ℂ K] [TopologicalSpace K]
  {D' : Curved.Coefficients K} {Obj : Type*}

/-- Identifications of coefficients and of the two modules at a fixed level. -/
structure LevelModel (W : FreeTower) (T : HomCoordinates Obj D') (U V : Obj) (r : ℕ) where
  coeff : K ≃ₐ[ℂ] W.L.K r
  coeff_grade : ∀ i a, a ∈ D'.grade i ↔ coeff a ∈ (W.L.coeff r).grade i
  src : T.Space U ≃L[ℂ] W.L.M r
  tgt : T.Space V ≃L[ℂ] W.L.N r
  src_act : ∀ a x, src ((T.conn U).act a x) = (W.L.src r).act (coeff a) (src x)
  tgt_act : ∀ a y, tgt ((T.conn V).act a y) = (W.L.tgt r).act (coeff a) (tgt y)
  src_grade : ∀ i x, x ∈ (T.conn U).grade i ↔ src x ∈ (W.L.src r).grade i
  tgt_grade : ∀ i y, y ∈ (T.conn V).grade i ↔ tgt y ∈ (W.L.tgt r).grade i
  src_chain : ∀ x, (W.L.src r).d (src x) = src ((T.conn U).d x)
  tgt_chain : ∀ y, (W.L.tgt r).d (tgt y) = tgt ((T.conn V).d y)

namespace LevelModel

variable {W : FreeTower} {T : HomCoordinates Obj D'} {U V : Obj} {r : ℕ}
  (H : LevelModel W T U V r)

/-- Conjugation on the ambient spaces of continuous operators. -/
def conjugate : (T.Space U →L[ℂ] T.Space V) ≃L[ℂ] (W.L.M r →L[ℂ] W.L.N r) :=
  H.src.arrowCongr H.tgt

theorem conjugate_src (f : T.Space U →L[ℂ] T.Space V) (x : T.Space U) :
    H.conjugate f (H.src x) = H.tgt (f x) := by
  change H.tgt (f (H.src.symm (H.src x))) = _
  rw [H.src.symm_apply_apply]

/-- Conjugation and its inverse preserve degree and signed linearity. -/
theorem conjugate_mem_iff {i : ℤ} {f : T.Space U →L[ℂ] T.Space V} :
    H.conjugate f ∈ (W.L.src r).hom (W.L.tgt r) i ↔ f ∈ (T.conn U).hom (T.conn V) i := by
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · intro j x hx
      apply (H.tgt_grade (j + i) (f x)).mpr
      rw [← H.conjugate_src f x]
      exact hf.1 j (H.src x) ((H.src_grade j x).mp hx)
    · intro j a ha x
      apply H.tgt.injective
      rw [← H.conjugate_src f ((T.conn U).act a x), H.src_act,
        hf.2 j _ ((H.coeff_grade j a).mp ha), H.conjugate_src, map_smul H.tgt, H.tgt_act]
  · intro hf
    refine ⟨?_, ?_⟩
    · intro j z hz
      obtain ⟨x, rfl⟩ := H.src.surjective z
      rw [H.conjugate_src]
      exact (H.tgt_grade (j + i) _).mp (hf.1 j x ((H.src_grade j x).mpr hz))
    · intro j α hα z
      obtain ⟨a, rfl⟩ := H.coeff.surjective α
      obtain ⟨x, rfl⟩ := H.src.surjective z
      rw [← H.src_act, H.conjugate_src, hf.2 j a ((H.coeff_grade j a).mpr hα),
        map_smul H.tgt, H.tgt_act, H.conjugate_src]

/-- Restrict the conjugated operator to the generators and regroup into blocks. -/
def block : T.E U V →ₗ[ℂ] W.tower.X r :=
  (W.ofReading r).comp
    (((W.X.gen r).precomp (τ := RingHom.id ℂ) (W.L.N r)).toLinearMap.comp
      (H.conjugate.toLinearEquiv.toLinearMap.comp (T.eval U V)))

theorem block_homogeneous (i : ℤ) (f : T.E U V) (hf : f ∈ (T.cochain U V).grade i) :
    H.block f ∈ (W.tower.C r).grade i ∧ W.operator r (H.block f) = H.conjugate (T.eval U V f) := by
  have mem : H.conjugate (T.eval U V f) ∈ (W.L.src r).hom (W.L.tgt r) i :=
    H.conjugate_mem_iff.mpr (T.eval_mem_iff.mpr hf)
  obtain ⟨x, hx⟩ := (W.L.coord r i).surjective ⟨H.conjugate (T.eval U V f), mem⟩
  have op : W.operator r x.val = H.conjugate (T.eval U V f) := by
    rw [W.operator_grade r i x, hx]
  have eq : H.block f = x.val := by
    apply W.eq_of_generator r
    intro b
    rw [op]
    exact W.ofReading_apply r ((H.conjugate (T.eval U V f)).comp (W.X.gen r)) b
  rw [eq]
  exact ⟨x.property, op⟩

theorem block_grade (i : ℤ) (f : T.E U V) (hf : f ∈ (T.cochain U V).grade i) :
    H.block f ∈ (W.tower.C r).grade i :=
  (H.block_homogeneous i f hf).1

theorem operator_block_eq (f : T.E U V) :
    W.operator r (H.block f) = H.conjugate (T.eval U V f) := by
  revert f
  refine T.on_grades (U := U) (V := V) ?_ ?_ ?_
  · exact fun i f hf ↦ (H.block_homogeneous i f hf).2
  · simp only [map_zero]
  · intro f g hf hg
    simp only [map_add, hf, hg]

/-- The generator reading recovers the operator on every source vector. -/
theorem operator_block (f : T.E U V) (x : T.Space U) :
    W.operator r (H.block f) (H.src x) = H.tgt (T.eval U V f x) := by
  rw [H.operator_block_eq, H.conjugate_src]

theorem block_injective : Function.Injective H.block := by
  intro f g h
  apply T.faithful U V
  apply H.conjugate.injective
  rw [← H.operator_block_eq, ← H.operator_block_eq, h]

/-- Pull back a homogeneous operator and recover its coordinates by faithful evaluation. -/
theorem onto (i : ℤ) (y : W.tower.X r) (hy : y ∈ (W.tower.C r).grade i) :
    ∃ f, f ∈ (T.cochain U V).grade i ∧ H.block f = y := by
  let z : W.A.blocks.grade r i := ⟨y, hy⟩
  have mem : H.conjugate.symm (W.operator r y) ∈ (T.conn U).hom (T.conn V) i := by
    apply H.conjugate_mem_iff.mp
    rw [H.conjugate.apply_symm_apply]
    change W.operator r z.val ∈ (W.L.src r).hom (W.L.tgt r) i
    rw [W.operator_grade r i z]
    exact (W.L.coord r i z).property
  obtain ⟨f, hf⟩ := T.hom_mem_range mem
  refine ⟨f, T.eval_mem_iff.mp ?_, ?_⟩
  · rw [hf]
    exact mem
  · apply W.operator_injective r
    rw [H.operator_block_eq, hf, H.conjugate.apply_symm_apply]

theorem block_bijective : Function.Bijective H.block := by
  refine ⟨H.block_injective, ?_⟩
  apply LinearMap.range_eq_top.mp
  apply top_le_iff.mp
  rw [← W.L.differential.spans r]
  apply iSup_le
  intro i y hy
  obtain ⟨f, _, hf⟩ := H.onto i y hy
  exact ⟨f, hf⟩

theorem block_chain (f : T.E U V) :
    (W.tower.C r).d (H.block f) = H.block ((T.cochain U V).d f) := by
  revert f
  refine T.on_grades (U := U) (V := V) ?_ ?_ ?_
  · intro i f hf
    apply W.operator_injective r
    rw [W.operator_d r i _ (H.block_grade i f hf)]
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := H.src.surjective z
    simp only [Curved.Connection.homD_apply, H.operator_block, H.src_chain, H.tgt_chain,
      T.eval_d hf, map_sub, map_smul]
  · simp only [map_zero]
  · intro f g hf hg
    simp only [map_add, hf, hg]

/-- The level chart for the topology induced by the block reading. -/
def chart (top : Topology.IsInducing H.block) : CochainChart (T.cochain U V) (W.tower.C r) :=
  CochainChart.ofGrades _ _ H.block H.block_injective H.block_grade H.onto
    (W.L.differential.spans r) H.block_chain top

@[simp] theorem chart_apply (top : Topology.IsInducing H.block) (f : T.E U V) :
    (H.chart top).e f = H.block f := rfl

end LevelModel
end HomDescent.FreeTower
