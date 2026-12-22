module

public import HomDescent.Components

/-!
# The two signed insertions of a generator component

On a block of form degree `q` and cochain degree `d`, target extension
contributes the sign `(-1)^q`. The source term combines the differential
sign `(-1)^d` with the extension sign `(-1)^(d*k)`.
-/

@[expose] public section

noncomputable section
namespace HomDescent

universe ui us ux ua ub ud

variable {B : Blocks.{ui,us,ux}} {P : Factors B} {L : B.ModuleLevels}
  {G : Tower.Coordinates.{ua,ub,ud,ux} L.differential.tower} {R : G.Regularizer}

namespace GeneratorCoordinates

variable (A : GeneratorCoordinates P L G R)

def restrict (n : ℕ) (i : B.I) : B.Block n i →L[ℂ] G.B →L[ℂ] (P.tensor n i).X :=
  (ContinuousLinearMap.compL ℂ G.B (B.Y i n) _ (P.view n i).toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℂ G.B (B.B i) (B.Y i n)).flip (A.sourceProj i))

theorem restrict_apply (n i) (u : B.Block n i) (b : G.B) :
    A.restrict n i u b = P.view n i (u (A.sourceProj i b)) := rfl

/-- Place the output fiber of a single block in the total target fiber. -/
def expand (n : ℕ) (i : B.I) : B.Block n i →L[ℂ] G.B →L[ℂ] (A.expanded n i).X :=
  (ContinuousLinearMap.compL ℂ G.B _ _
    ((P.tensor n i).right (A.expanded n i) (A.targetIncl i))).comp (A.restrict n i)

theorem expand_apply (n i) (u : B.Block n i) (b : G.B) :
    A.expand n i u b = (P.tensor n i).right (A.expanded n i) (A.targetIncl i)
      (A.restrict n i u b) := rfl

theorem regroup_apply (n) (x : B.X n) (b : G.B) :
    blocksOp L G n x b =
      ∑ i, (A.expanded n i).map (G.tensor n) (A.embed n i) (A.expand n i (x i) b) :=
  A.regroup n x b

end GeneratorCoordinates

namespace Component

variable {A : GeneratorCoordinates P L G R} {k : ℕ} (F : Component A k)

/-- The sign of the source contribution before subtracting it. -/
def sourceSign (d : ℤ) (k : ℕ) : ℂ := (-1 : ℂ) ^ d * (-1 : ℂ) ^ (d * (k : ℤ))

def targetOp (n : ℕ) (i : B.I) : B.Block n i →L[ℂ] G.B →L[ℂ] (G.tensor (n + k)).X :=
  ((P.tensor n i).target (F.Q n) (G.tensor (n + k)) (F.left n i) G.B
    ((F.target n).comp (A.targetIncl i))).comp (A.restrict n i)

def sourceOp (n : ℕ) (i : B.I) : B.Block n i →L[ℂ] G.B →L[ℂ] (G.tensor (n + k)).X :=
  ((F.W n).source (A.expanded n i) (G.tensor (n + k)) (F.right n i) G.B
    (F.source n)).comp (A.expand n i)

theorem targetOp_apply (n i) (u : B.Block n i) (b : G.B) :
    F.targetOp n i u b = (P.tensor n i).insert (F.Q n) (G.tensor (n + k))
      (F.left n i) ((F.target n).comp (A.targetIncl i)) (A.restrict n i u b) := rfl

theorem sourceOp_apply (n i) (u : B.Block n i) (b : G.B) :
    F.sourceOp n i u b = (F.W n).insert (A.expanded n i) (G.tensor (n + k))
      (F.right n i) (A.expand n i u) (F.source n b) := rfl

/-- A single input column in total generator coordinates. -/
def action (n : ℕ) (i : B.I) : B.Block n i →L[ℂ] G.B →L[ℂ] (G.tensor (n + k)).X :=
  (-1 : ℂ) ^ B.form i • F.targetOp n i - sourceSign (B.degree i) k • F.sourceOp n i

/-- The same column in the original finite product of Hom blocks. -/
def col (n : ℕ) (i : B.I) : B.Block n i →L[ℂ] B.X (n + k) :=
  (blocksOp L G (n + k)).symm.toContinuousLinearMap.comp (F.action n i)

theorem op_col (n i) (u : B.Block n i) (b : G.B) :
    blocksOp L G (n + k) (F.col n i u) b =
      (-1 : ℂ) ^ B.form i • F.targetOp n i u b -
        sourceSign (B.degree i) k • F.sourceOp n i u b := by
  have h : blocksOp L G (n + k) (F.col n i u) = F.action n i u :=
    (blocksOp L G (n + k)).apply_symm_apply _
  rw [h, action, sub_apply, smul_apply, smul_apply, sub_apply, smul_apply, smul_apply]

end Component
end HomDescent
