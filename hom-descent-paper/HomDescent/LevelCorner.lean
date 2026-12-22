module

public import HomDescent.LinearCorner
public import HomDescent.BlockProjector
public import HomDescent.LevelChart

/-!
# Continuity of the completed corner projection

Transport the two module idempotents to the Banach level. Their action
on the generator reading is the bounded block projection, which gives
continuity in the induced topology on the ambient Hom space.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FreeTower.LevelModel

variable {K : Type*} [Ring K] [Algebra ℂ K] [TopologicalSpace K]
  {D' : Curved.Coefficients K} {Obj : Type*} {T : HomCoordinates Obj D'}
  {W : FreeTower} {U V U' V' : Obj} {r : ℕ} (H : LevelModel W T U' V' r)

/-- The two transported idempotents act on the reading by the block projection. -/
theorem block_corner (C : T.LinearCorner U V U' V') (f : T.E U' V') :
    H.block (C.incl (C.retr f)) =
      W.project r (H.src.arrowCongr H.src C.left.val) (H.tgt.arrowCongr H.tgt C.right.val)
        (H.block f) := by
  apply W.eq_of_generator r
  intro b
  rw [W.project_generator]
  obtain ⟨x, hx⟩ := H.src.surjective (W.X.gen r b)
  rw [← hx, H.operator_block, C.eval_project, ContinuousLinearEquiv.arrowCongr_apply,
    ContinuousLinearEquiv.arrowCongr_apply, H.src.symm_apply_apply, H.operator_block,
    H.tgt.symm_apply_apply]

/-- The generator topology makes the corner projection continuous. -/
theorem continuous_corner (top : Topology.IsInducing H.block) (C : T.LinearCorner U V U' V') :
    Continuous (fun f ↦ C.incl (C.retr f)) := by
  apply top.continuous_iff.mpr
  change Continuous (fun f ↦ H.block (C.incl (C.retr f)))
  simp_rw [H.block_corner C]
  exact (W.project r (H.src.arrowCongr H.src C.left.val)
    (H.tgt.arrowCongr H.tgt C.right.val)).continuous.comp top.continuous

end HomDescent.FreeTower.LevelModel
