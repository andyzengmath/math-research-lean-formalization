module

public import HomDescent.LinearCorner
public import HomDescent.BlockProjector
public import HomDescent.SmoothChart

/-!
# Continuity of the smooth Hom corner

Each Banach block of the corner projection is obtained by extending the
two module projectors and composing the completed operator with them.
The block readings induce the topology on the smooth free Hom space.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FreeTower.SmoothModel

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {Obj : Type*} {S : HomCoordinates Obj D}
  {W : FreeTower} {U V U' V' : Obj}

/-- The smooth corner projection acts blockwise by the two extended projectors. -/
theorem block_corner (P : VectorTower W S U' V') (C : S.LinearCorner U V U' V')
    (n : ℕ) (f : S.E U' V') :
    P.block n (C.incl (C.retr f)) = W.project n
      ((P.src n).extend (P.src n) (P.coeff n).grade C.left).val
      ((P.tgt n).extend (P.tgt n) (P.coeff n).grade C.right).val (P.block n f) := by
  apply W.eq_of_generator n
  intro b
  rw [W.project_generator, ← P.gen_eq, P.operator_block, C.eval_project,
    (P.src n).extend_vector, P.operator_block, (P.tgt n).extend_vector]

/-- Continuity of extraction followed by insertion in the smooth free Hom topology. -/
theorem continuous_corner {P : VectorTower W S U' V'} (H : SmoothModel P)
    (C : S.LinearCorner U V U' V') : Continuous (fun f ↦ C.incl (C.retr f)) := by
  apply H.topology.continuous_iff.mpr
  refine continuous_pi fun n ↦ ?_
  change Continuous fun f ↦ P.block n (C.incl (C.retr f))
  simp_rw [block_corner P C n]
  have hb : Continuous (P.block n) := continuous_pi_iff.mp H.topology.continuous n
  exact (W.project n ((P.src n).extend (P.src n) (P.coeff n).grade C.left).val
    ((P.tgt n).extend (P.tgt n) (P.coeff n).grade C.right).val).continuous.comp hb

end HomDescent.FreeTower.SmoothModel
