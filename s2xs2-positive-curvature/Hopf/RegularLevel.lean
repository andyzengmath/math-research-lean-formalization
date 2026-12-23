import Hopf.LevelEquations
import Hopf.ScreenDetection

/-!
# Local regular equations for the zero planes

The ambient space consists of a pair of points and two ordered columns. Near
each flat frame the zero locus is exactly the vanishing set of a smooth map to
ten real coordinates whose differential is onto at the frame.
-/

noncomputable section
open Filter Topology
open scoped ContDiff

namespace Hopf.Ambient.Cheeger

attribute [local irreducible] flags sec areaX areaY areaRot

private theorem visible_open (p : E) (m : Vec) :
    IsOpen {q : Columns | visible p m q.1 q.2.1 q.2.2} := by
  unfold visible
  have e : IsOpen {v : E | dot m (v.1 + v.2) ≠ 0} := by
    apply isOpen_ne_fun _ continuous_const
    unfold dot
    fun_prop
  have h₁ := e.preimage (show Continuous (fun q : Columns ↦ q.2.1) by fun_prop)
  have h₂ := e.preimage (show Continuous (fun q : Columns ↦ q.2.2) by fun_prop)
  refine IsOpen.and ?_ (IsOpen.and ?_ (h₁.union h₂))
  all_goals
    apply isOpen_ne_fun _ continuous_const
    unfold dot
    fun_prop

theorem visible_near {z : Frame ℝ} {m : Vec} (hm : dot m m = 1) (hp : aligned m z.p)
    (hu : aligned m z.u) (hv : aligned m z.v) :
    ∀ᶠ q in 𝓝 (columns z), visible z.p m q.1 (encode q).2.1 (encode q).2.2 := by
  have hd := (denominator_pos _ z.hp).ne'
  have hc := (encode_smooth (columns z) hd).continuousAt
  obtain ⟨a, b, c, d, hA, hB, hD⟩ := flag_basis hm hp hu hv
  have h : visible z.p m z.p (flags z.p z.u) (flags z.p z.v) := by
    rw [hA, hB]
    exact axial_visible z.hp hm hD
  exact hc.eventually ((visible_open z.p m).eventually_mem (x := encode (columns z)) h)

theorem areaTriple_zero_iff (x : Frame ℝ) : areaTriple x = 0 ↔ sec 0 0 x = 0 := by
  rw [background_zero_iff_cross]
  simp only [areaTriple, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, and_assoc, areaX,
    areaY, areaRot, zeroCross]

theorem level_zero_iff {p : E} {m : Vec} (hp : unitSphereProduct p) (hm : dot m m = 1)
    (ha : aligned m p) {q : Columns} (hi : Independent q.2.1 q.2.2)
    (hk : visible p m q.1 (encode q).2.1 (encode q).2.2) :
    levelEquations p m q = 0 ↔ ∃ x : Frame ℝ, columns x = q ∧ sec 0 0 x = 0 := by
  constructor
  · intro he
    have hc : sphereEquations q = 0 := congrArg Prod.fst he
    obtain ⟨hq, hu, hv⟩ := (sphereEquations_zero q).mp hc
    let x : Frame ℝ := ⟨q.1, q.2.1, q.2.2, hq, hu, hv, hi⟩
    refine ⟨x, rfl, (areaTriple_zero_iff x).mp ?_⟩
    rw [areas_eq_flags]
    have h := screen_zero_iff hp hm ha hq (flags_tangent q.1 q.2.1)
      (flags_tangent q.1 q.2.2) hk
    exact h.mp (congrArg Prod.snd he)
  · rintro ⟨x, rfl, hx⟩
    rw [level_frame, (areaTriple_zero_iff x).mpr hx, map_zero]
    rfl

/-- A regular level presentation in the original eighteen coordinates.
The four additional equations detect flatness inside the twelve-dimensional
space of admissible frame velocities. -/
theorem regular_level {z : Frame ℝ} (hz : sec 0 0 z = 0) :
    ∃ F : Columns → E × Four,
      (∀ᶠ q in 𝓝 (columns z), ContDiffAt ℝ ∞ F q ∧
        (F q = 0 ↔ ∃ x : Frame ℝ, columns x = q ∧ sec 0 0 x = 0)) ∧
      Function.Surjective (fderiv ℝ F (columns z)) ∧
      LinearMap.ker (fderiv ℝ F (columns z)).toLinearMap = torusSpace z := by
  obtain ⟨m, hm, hp, hu, hv⟩ := (background_zero_iff_torus z).mp hz
  refine ⟨levelEquations z.p m, ?_, level_surjective hm hp hu hv, level_kernel hm hp hu hv⟩
  have hd : ContinuousAt (fun w : Columns ↦ denominator w.1) (columns z) := by
    unfold denominator dot
    fun_prop
  have hc := hd.eventually_ne (denominator_pos _ z.hp).ne'
  have hi := independent_near_columns (z := z) (t := columns z) contDiffAt_id rfl
  filter_upwards [visible_near hm hp hu hv, hc, hi] with q hk hq h
  exact ⟨level_smooth _ _ hq, level_zero_iff z.hp hm hp h hk⟩

end Hopf.Ambient.Cheeger
