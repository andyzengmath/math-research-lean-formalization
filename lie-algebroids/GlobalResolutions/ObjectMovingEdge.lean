module

public import GlobalResolutions.ObjectSubinterval
public import GlobalResolutions.TwistFamilies

@[expose] public section

/-!
# Joint smoothness of object edges with moving endpoints

Treat both endpoints as external parameters. The affine sample point and
the signed speed are smooth through the diagonal, so the same local
coefficient extensions work for forward, reversed and collapsed intervals.
-/

open Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.Twist

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin 0 → ℤ) (f : Components (Input 0) E A 0)

private def movingEdge : Components (Input 0) (E × ℝ × ℝ) A 0 :=
  fun i d z => subinterval f z.1.2.1 z.1.2.2 i d (z.1.1, z.2)

private theorem objectValue_movingEdge :
    objectValue m (movingEdge f) =
      fun z => objectValue m (subinterval f z.2.1 z.2.2) z.1 := by
  funext z
  unfold objectValue
  exact congrArg (_ + ·) (tsum_congr fun _ => rfl)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} (hf : SmoothPositive P f)

include hf

private theorem smoothPositive_movingEdge :
    SmoothPositive (P ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) (movingEdge f) := by
  let speed : (E × ℝ × ℝ) × Times 1 → ℝ := fun z => z.1.2.2 - z.1.2.1
  let H : (E × ℝ × ℝ) × Times 1 → E × Times 1 :=
    fun z => (z.1.1, fun _ => z.1.2.1 + z.2 0 * speed z)
  have hs : ContDiff ℝ ∞ speed := by unfold speed; fun_prop
  have hH : ContDiff ℝ ∞ H := by unfold H; fun_prop
  have maps : MapsTo H ((P ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ×ˢ ordered 1)
      (P ×ˢ ordered 1) := by
    intro z hz
    refine ⟨hz.1.1, fun _ _ => ?_, fun _ _ _ => le_rfl⟩
    exact (convex_Icc _ _).add_smul_sub_mem hz.1.2.1 hz.1.2.2 (hz.2.1 0 (mem_univ _))
  intro i y hy
  obtain ⟨V, g, hV, hyV, hg, he⟩ := hf i _ (maps hy)
  refine ⟨H ⁻¹' V, fun z => speed z ^ i.2.succ.val • g (H z),
    hV.preimage hH.continuous, hyV,
    (hs.pow _).contDiffOn.smul (hg.comp hH.contDiffOn (fun _ hz => hz)), ?_⟩
  intro z hz
  dsimp only
  rw [← he ⟨maps hz.1, hz.2⟩]
  apply ContinuousAlternatingMap.ext
  intro v
  exact subinterval_apply f z.1.1 z.1.2.1 z.1.2.2 i.1 i.2.succ z.2 v

variable [FiniteDimensional ℝ E] [CompleteSpace A]

/-- One smooth ambient extension for the entire family in the external
parameter and both endpoints of the interval. -/
theorem extend_object_subinterval :
    ∃ (U : Set (E × ℝ × ℝ)) (g : E × ℝ × ℝ → A), IsOpen U ∧
      P ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ⊆ U ∧ ContDiffOn ℝ ∞ g U ∧
      EqOn (fun z => objectValue m (subinterval f z.2.1 z.2.2) z.1) g
        (P ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by
  rw [← objectValue_movingEdge]
  exact extend_object m _ (smoothPositive_movingEdge f hf)

/-- The actual object terms converge normally with every joint within
derivative on the parameter set times the closed endpoint square. -/
theorem normal_object_subinterval (hP : UniqueDiffOn ℝ P) :
    Normal (P ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
      (fun n z => objectTerm m (subinterval f z.2.1 z.2.2) n z.1)
      (fun z => objectValue m (subinterval f z.2.1 z.2.2) z.1) := by
  have ht : objectTerm m (movingEdge f) =
      fun n z => objectTerm m (subinterval f z.2.1 z.2.2) n z.1 := by
    funext n z
    cases n <;> rfl
  have hI := uniqueDiffOn_Icc (show (0 : ℝ) < 1 from zero_lt_one)
  rw [← ht, ← objectValue_movingEdge]
  exact normal_object_series m _ (smoothPositive_movingEdge f hf) (hP.prod (hI.prod hI))

end GlobalResolutions.Kernel.Twist
