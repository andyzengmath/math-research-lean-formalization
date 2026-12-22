module

public import HomDescent.ScaleSummand
public import HomDescent.CrossReading

/-!
# Comparison and descent for two strict summands

In generator coordinates, projecting an ambient Hom operator is bounded
at each level. The insertion and extraction squares then compress the
analytic comparison to the corner. The four corners used for descent
are all taken at the prescribed level.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FormScale.Estimates

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  {D : Curved.Coefficients A} {b N : ℕ} {F : FormScale D b N}
  (H : F.Estimates)

/-- Composition by fixed maps is continuous in the two Banach generator charts. -/
theorem level_continuous (n : ℕ) {U V U' V' : F.FreeObject}
    (s : (H.completed n).Space U' →L[ℂ] (H.completed n).Space U)
    (t : (H.completed n).Space V →L[ℂ] (H.completed n).Space V')
    (f : (H.completed n).E U V → (H.completed n).E U' V')
    (h : ∀ x z, (H.completed n).eval U' V' (f x) z = t ((H.completed n).eval U V x (s z))) :
    Continuous f := by
  let W := H.freeTower U V
  let Z := H.freeTower U' V'
  have eq : f = ⇑(W.crossReading Z n n s t) := by
    funext x
    apply Z.eq_of_generator
    intro v
    exact (h x (Z.X.gen n v)).trans (W.crossReading_generator Z n n s t x v).symm
  rw [eq]
  exact (W.crossReading Z n n s t).continuous

variable (U V : F.Summand)

theorem level_project (n : ℕ) : Continuous ((H.levelSplits n).project U V) := by
  let J := H.levelSplits n
  apply H.level_continuous n (J.idempotent U).val (J.idempotent V).val
  intro x z
  exact DFunLike.congr_fun (J.eval_project U V x) z

theorem project_commutes (n : ℕ) (x : H.smooth.E U.ambient V.ambient) :
    (H.extension n).change U.ambient V.ambient (H.smoothSplits.project U V x) =
      (H.levelSplits n).project U V ((H.extension n).change U.ambient V.ambient x) :=
  (H.matched n).change_project U V x

theorem smooth_project : Continuous (H.smoothSplits.project U V) := by
  let W := H.freeTower U.ambient V.ambient
  change Continuous (H.smoothSplits.project U V : W.tower.limit → W.tower.limit)
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  refine continuous_pi fun n ↦ ?_
  have eq (x : W.tower.limit) : W.tower.eval n (H.smoothSplits.project U V x) =
      (H.levelSplits n).project U V (W.tower.eval n x) := by
    exact (H.change_eq U.ambient V.ambient n _).symm.trans
      ((H.project_commutes U V n x).trans
        (congrArg ((H.levelSplits n).project U V) (H.change_eq U.ambient V.ambient n x)))
  change Continuous (fun x : W.tower.limit ↦ W.tower.eval n (H.smoothSplits.project U V x))
  simp_rw [eq]
  exact (H.level_project U V n).comp (W.tower.eval n).continuous

theorem corner_continuous (n : ℕ) : Continuous ((H.cornerExtension n).change U V) :=
  (H.matched n).continuous U V (H.continuous_change U.ambient V.ambient n)

def cornerProjection (n : ℕ) :=
  (H.cornerExtension n).projection (fun X Y ↦ H.corner_continuous X Y n)

-- The change of ambient labels compares the two dependent Hom spaces.
set_option maxHeartbeats 700000 in
/-- The full comparison input at the caller's absolute level. -/
def cornerPresentation (j : ℕ) (hj : b + N ≤ j) :
    Presentation b N j (H.smoothSplits.coordinates.cochain U V)
      ((H.levelSplits (j - (b + N))).coordinates.cochain U V)
      ((H.cornerProjection (j - (b + N))).proj U V) := by
  let n := j - (b + N)
  have p := (H.matched n).presentation U V (b := b) (N := N) (ℓ := b + N + n)
    (H.smooth_project U V) (H.level_project U V n)
    (H.continuous_change U.ambient V.ambient n) (H.presentation U.ambient V.ambient n)
  rw [show b + N + n = j from Nat.add_sub_of_le hj] at p
  exact p

/-- Hom comparison for a pair of closed summands of free modules. -/
def cornerComparison (j : ℕ) (hj : b + N ≤ j) :
    Comparison (H.smoothSplits.coordinates.cochain U V)
      ((H.levelSplits (j - (b + N))).coordinates.cochain U V)
      ((H.cornerProjection (j - (b + N))).proj U V) :=
  (H.cornerPresentation U V j hj).compare

/-- Descent recovers the two given classes on the completed images at the same level. -/
theorem cornerDescent (j : ℕ) (hj : b + N ≤ j)
    (e : Curved.ModuleHomotopyEquiv ((H.levelSplits (j - (b + N))).conn U)
      ((H.levelSplits (j - (b + N))).conn V)) :
    ∃ l : Curved.ModuleHomotopyEquiv (H.smoothSplits.conn U) (H.smoothSplits.conn V),
      Curved.Recovers ((H.levelSplits (j - (b + N))).conn U)
        ((H.levelSplits (j - (b + N))).conn V) e.f.val
        ((H.cornerExtension (j - (b + N))).extend U V l.f).val ∧
      Curved.Recovers ((H.levelSplits (j - (b + N))).conn V)
        ((H.levelSplits (j - (b + N))).conn U) e.g.val
        ((H.cornerExtension (j - (b + N))).extend V U l.g).val :=
  (H.cornerExtension (j - (b + N))).descent
    (fun X Y ↦ H.corner_continuous X Y (j - (b + N)))
    (H.cornerPresentation U V j hj) (H.cornerPresentation V U j hj)
    (H.cornerPresentation U U j hj) (H.cornerPresentation V V j hj) e

end HomDescent.FormScale.Estimates
