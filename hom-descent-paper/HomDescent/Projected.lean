module

public import HomDescent.SignedAction

/-!
# Projecting each insertion to the original level

The two multiplication orders are checked on coefficients. The target
calculation first extends to the whole input tensor. The source calculation
keeps the Hom operator fixed while extending in the generator tensor.
-/

@[expose] public section

noncomputable section
namespace HomDescent.Component

universe ui us ux ua ub ud

variable {B : Blocks.{ui,us,ux}} {P : Factors B} {L : B.ModuleLevels}
  {G : Tower.Coordinates.{ua,ub,ud,ux} L.differential.tower} {R : G.Regularizer}
variable {A : GeneratorCoordinates P L G R} {k : ℕ} (F : Component A k)

def input (n : ℕ) : G.B →L[ℂ] L.M n := (F.realize n).comp (F.source n)

def targetValue (n : ℕ) : G.C →L[ℂ] (G.tensor n).X :=
  ((F.Q n).map (G.tensor n) (F.project n)).comp (F.target n)

/-- Extend the target component as a graded map of degree one. -/
def targetAt (n : ℕ) : (G.tensor n).X →L[ℂ] (G.tensor n).X :=
  (G.tensor n).insert (G.tensor n) (G.tensor n) ((A.mul n).comp (A.parity n))
    (F.targetValue n)

def output (n : ℕ) : L.N n →L[ℂ] L.N n :=
  (A.out n).toContinuousLinearMap.comp
    ((F.targetAt n).comp (A.out n).symm.toContinuousLinearMap)

theorem output_out (n : ℕ) (y : (G.tensor n).X) :
    F.output n (A.out n y) = A.out n (F.targetAt n y) := by
  change A.out n (F.targetAt n ((A.out n).symm (A.out n y))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- Projection of a target column, including the sign from its form degree. -/
theorem target_down (n i) (u : B.Block n i) (b : G.B) :
    (-1 : ℂ) ^ B.form i • (G.tensor (n + k)).map (G.tensor n) (G.drop n k)
      (F.targetOp n i u b) =
    F.targetAt n ((A.expanded n i).map (G.tensor n) (A.embed n i) (A.expand n i u b)) :=
  (P.tensor n i).target_project (A.expanded n i) (F.Q n) (G.tensor (n + k)) (G.tensor n)
    (A.targetIncl i) (A.embed n i) (F.project n) (G.drop n k) (F.left n i) (A.mul n)
    (A.parity n) _ (F.left_drop n i) (A.parity_eq n i) (F.target n) (A.restrict n i u b)

/-- The regular action on pure tensors determines the action on every tensor. -/
theorem act (n : ℕ) (w : F.F n) (y : (G.tensor n).X) :
    A.out n ((G.tensor n).map (G.tensor n) (A.mul n (F.project n w)) y) =
      (L.tgt n).act (F.asCoeff n w) (A.out n y) := by
  have h : (A.out n).toContinuousLinearMap.comp
      ((G.tensor n).map (G.tensor n) (A.mul n (F.project n w))) =
      ((L.tgt n).act (F.asCoeff n w)).comp (A.out n).toContinuousLinearMap := by
    apply (G.tensor n).hom_ext
    intro a c
    rw [ContinuousLinearMap.comp_apply, Projective.map_tmul]
    exact F.act_tmul n w a c
  exact DFunLike.congr_fun h y

/-- Fix an arbitrary input operator. The resulting insertion is linear in
the source generator tensor, where the pure-tensor test is valid. -/
def onSource (n i) (u : B.Block n i) : (F.W n).X →L[ℂ] (G.tensor n).X :=
  ((G.tensor (n + k)).map (G.tensor n) (G.drop n k)).comp
    ((F.W n).insert (A.expanded n i) (G.tensor (n + k)) (F.right n i) (A.expand n i u))

theorem onSource_tmul (n i) (u : B.Block n i) (w : F.F n) (b : G.B) :
    F.onSource n i u ((F.W n).tmul w b) =
      (G.tensor n).map (G.tensor n) (A.mul n (F.project n w))
        ((A.expanded n i).map (G.tensor n) (A.embed n i) (A.expand n i u b)) := by
  rw [onSource, ContinuousLinearMap.comp_apply, Projective.insert_tmul]
  exact (A.expanded n i).source_project (G.tensor (n + k)) (G.tensor n)
    (A.embed n i) (F.project n) (G.drop n k) (F.right n i) (A.mul n)
    (F.right_drop n i) w (A.expand n i u b)

end HomDescent.Component
