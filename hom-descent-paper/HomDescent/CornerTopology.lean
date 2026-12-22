module

public import HomDescent.CrossReading
public import HomDescent.InducedCorner

/-!
# Independence of the induced Hom topology

Given two strict presentations of the same pair, extract from one free Hom
space and insert into the other. On smooth Hom this map is continuous in
every generator reading by balanced scalar extension. On completed Hom the
level identifications transport both fixed module maps to bounded operators.
The two composites with insertion compare the induced topologies.
-/

@[expose] public section

noncomputable section
namespace HomDescent

universe w

variable {A K : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  [Ring K] [Algebra ℂ K] [TopologicalSpace K]
  {D : Curved.Coefficients A} {D' : Curved.Coefficients K} {Obj : Type*}
  {S : HomCoordinates Obj D} {T : HomCoordinates Obj D'}
  {U V U₁ V₁ U₂ V₂ : Obj}

namespace HomCoordinates.LinearCorner

variable (C : S.LinearCorner U V U₁ V₁) (B : S.LinearCorner U V U₂ V₂)

/-- The subspace topology on the corner, before comparing presentations. -/
abbrev induced : TopologicalSpace (S.E U V) :=
  TopologicalSpace.induced C.incl (S.homTopology U₁ V₁)

theorem retr_incl (f : S.E U V) : C.retr (C.incl f) = f := by
  apply S.faithful U V
  rw [C.eval_retr, C.eval_incl, C.source.extract_insert]

theorem induced_le (h : Continuous (fun f ↦ B.incl (C.retr f))) : C.induced ≤ B.induced := by
  have he : (fun f ↦ B.incl (C.retr f)) ∘ C.incl = ⇑B.incl :=
    funext fun f ↦ congrArg B.incl (C.retr_incl f)
  have le := induced_mono (g := ⇑C.incl) h.le_induced
  rw [induced_compose, he] at le
  exact le

theorem isInducing_iff (h : C.induced = B.induced) :
    Topology.IsInducing C.incl ↔ Topology.IsInducing B.incl :=
  ⟨fun hc ↦ ⟨hc.eq_induced.trans h⟩, fun hb ↦ ⟨hb.eq_induced.trans h.symm⟩⟩

end HomCoordinates.LinearCorner

namespace FreeTower

variable {W : FreeTower} {Z : FreeTower}

/-- The two towers use the same projected coefficients at each shifted level.
The Banach targets of the balanced universal properties share universe `w`. -/
def VectorTower.CommonCoefficients (P : VectorTower.{w} W S U₁ V₁)
    (Q : VectorTower.{w} Z S U₂ V₂) : Prop :=
  ∀ n, (P.coeff n).Identified (Q.coeff n)

namespace SmoothModel

variable {P : VectorTower.{w} W S U₁ V₁} {Q : VectorTower.{w} Z S U₂ V₂}

/-- Extend the fixed source map in the reverse direction and the target map
in the forward direction. Their action on the new generators gives each block. -/
theorem continuous_cross (H : SmoothModel P) (J : SmoothModel Q)
    (common : P.CommonCoefficients Q) (C : S.LinearCorner U V U₁ V₁)
    (B : S.LinearCorner U V U₂ V₂) : Continuous (fun f ↦ B.incl (C.retr f)) := by
  apply J.topology.continuous_iff.mpr
  refine continuous_pi fun n ↦ ?_
  change Continuous fun f ↦ Q.block n (B.incl (C.retr f))
  obtain ⟨s, hs⟩ := (common n).symm.extend (Q.src n) (P.src n) (C.crossSource B)
  obtain ⟨t, ht⟩ := (common n).extend (P.tgt n) (Q.tgt n) (C.crossTarget B)
  have eq (f : S.E U₁ V₁) : Q.block n (B.incl (C.retr f)) =
      W.crossReading Z n n s t (P.block n f) := by
    apply Z.eq_of_generator n
    intro b
    rw [W.crossReading_generator, ← Q.gen_eq, Q.operator_block, C.eval_cross, hs,
      P.operator_block, ht]
  simp_rw [eq]
  have cont : Continuous (P.block n) := continuous_pi_iff.mp H.topology.continuous n
  exact (W.crossReading Z n n s t).continuous.comp cont

theorem corner_topology_eq (H : SmoothModel P) (J : SmoothModel Q)
    (common : P.CommonCoefficients Q) (C : S.LinearCorner U V U₁ V₁)
    (B : S.LinearCorner U V U₂ V₂) : C.induced = B.induced := by
  apply le_antisymm
  · exact C.induced_le B (H.continuous_cross J common C B)
  · exact B.induced_le C (J.continuous_cross H (fun n ↦ (common n).symm) B C)

end SmoothModel

namespace LevelModel

variable {r k : ℕ} (H : LevelModel W T U₁ V₁ r) (J : LevelModel Z T U₂ V₂ k)

/-- The completed change of presentation in the two Banach charts. -/
theorem block_cross (C : T.LinearCorner U V U₁ V₁) (B : T.LinearCorner U V U₂ V₂)
    (f : T.E U₁ V₁) :
    J.block (B.incl (C.retr f)) = W.crossReading Z r k
      (J.src.arrowCongr H.src (C.crossSource B).val)
      (H.tgt.arrowCongr J.tgt (C.crossTarget B).val) (H.block f) := by
  apply Z.eq_of_generator k
  intro b
  rw [W.crossReading_generator]
  obtain ⟨x, hx⟩ := J.src.surjective (Z.X.gen k b)
  rw [← hx, J.operator_block, C.eval_cross, ContinuousLinearEquiv.arrowCongr_apply,
    ContinuousLinearEquiv.arrowCongr_apply, J.src.symm_apply_apply, H.operator_block,
    H.tgt.symm_apply_apply]

theorem continuous_cross (top : Topology.IsInducing H.block) (other : Topology.IsInducing J.block)
    (C : T.LinearCorner U V U₁ V₁) (B : T.LinearCorner U V U₂ V₂) :
    Continuous (fun f ↦ B.incl (C.retr f)) := by
  apply other.continuous_iff.mpr
  change Continuous fun f ↦ J.block (B.incl (C.retr f))
  simp_rw [H.block_cross J C B]
  exact (W.crossReading Z r k (J.src.arrowCongr H.src (C.crossSource B).val)
    (H.tgt.arrowCongr J.tgt (C.crossTarget B).val)).continuous.comp top.continuous

theorem corner_topology_eq (top : Topology.IsInducing H.block) (other : Topology.IsInducing J.block)
    (C : T.LinearCorner U V U₁ V₁) (B : T.LinearCorner U V U₂ V₂) :
    C.induced = B.induced :=
  le_antisymm (C.induced_le B (H.continuous_cross J top other C B))
    (B.induced_le C (J.continuous_cross H other top B C))

end LevelModel
end FreeTower

/-- Both corner topologies are independent of the chosen ambient free objects. -/
theorem BalancedFamily.FreePair.corner_topology_eq {E : BalancedFamily S T} {b N j : ℕ}
    (F : E.FreePair b N j U₁ V₁) (G : E.FreePair b N j U₂ V₂)
    (common : F.vectors.CommonCoefficients G.vectors)
    (C : S.LinearCorner U V U₁ V₁) (B : S.LinearCorner U V U₂ V₂) :
    C.induced = B.induced ∧ (E.completedCorner C).induced = (E.completedCorner B).induced :=
  ⟨F.smooth.corner_topology_eq G.smooth common C B,
    F.completed.corner_topology_eq G.completed F.topology G.topology
      (E.completedCorner C) (E.completedCorner B)⟩

end HomDescent
