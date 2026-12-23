import Hopf.CheegerHessian
import Hopf.CheegerNormalize

/-!
# Regular equations for planes and flat planes

The normalized frame equations add four independent rows to the original
sphere equations and to the regular level for flat frames. This realizes the
codimension-four calculation directly on a local choice of plane representatives.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

open Deformation

variable {t : ℝ} {L : Probe} {z : Frame ℝ}

def slice (L : Probe) : Set Columns :=
  {q | sphereEquations q = 0 ∧ rows L q = (1,0,0,1)}

theorem mem_slice (L : Probe) (x : Frame ℝ) :
    columns x ∈ slice L ↔ calibrates L x := by
  have h := (sphereEquations_zero (columns x)).mpr ⟨x.hp, x.hu, x.hv⟩
  exact (and_iff_right h).trans rows_identity

def inSlice {q : Columns} (h : q ∈ slice L) : Frame ℝ where
  p := q.1
  u := q.2.1
  v := q.2.2
  hp := ((sphereEquations_zero _).mp h.1).1
  hu := ((sphereEquations_zero _).mp h.1).2.1
  hv := ((sphereEquations_zero _).mp h.1).2.2
  independent := rows_independent h.2

abbrev sliceKernel (L : Probe) (V : Submodule ℝ Columns) : Submodule ℝ Columns :=
  V ⊓ LinearMap.ker (rows L).toLinearMap

private theorem slice_equations {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (h : calibrates L z) {G : Columns → Y} (hg : ContDiffAt ℝ ∞ G (columns z))
    (hs : Function.Surjective (fderiv ℝ G (columns z)))
    {V : Submodule ℝ Columns} (hk : LinearMap.ker (fderiv ℝ G (columns z)).toLinearMap = V)
    (hb : ∀ a, basisRate z a ∈ V) :
    let H := fun q ↦ (G q, rows L q - (1,0,0,1))
    Function.Surjective (fderiv ℝ H (columns z)) ∧
      LinearMap.ker (fderiv ℝ H (columns z)).toLinearMap = sliceKernel L V := by
  have d := (hg.differentiableAt (by simp)).hasFDerivAt.prodMk
    ((rows L).hasFDerivAt.sub_const (1,0,0,1))
  dsimp only
  rw [d.fderiv]
  refine ⟨slice_surjective h hs (fun a ↦ ?_), ?_⟩
  · exact LinearMap.mem_ker.mp (hk.symm ▸ hb a)
  · rw [← hk]
    apply Submodule.ext
    intro w
    exact ⟨fun e ↦ ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩, fun e ↦ Prod.ext e.1 e.2⟩

theorem regular_slice (h : calibrates L z) :
    ∃ H : Columns → E × Four,
      (∀ q, ContDiffAt ℝ ∞ H q ∧ (H q = 0 ↔ q ∈ slice L)) ∧
      Function.Surjective (fderiv ℝ H (columns z)) ∧
      LinearMap.ker (fderiv ℝ H (columns z)).toLinearMap = sliceKernel L (frameSpace z) := by
  refine ⟨_, ?_, slice_equations h (sphereEquations_smooth _) (sphereEquations_surjective z)
    (frame_kernel z) (basisRate_mem z)⟩
  intro q
  refine ⟨(sphereEquations_smooth q).prodMk ((rows L).contDiff.contDiffAt.sub contDiffAt_const),
    ?_⟩
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, sub_eq_zero, slice, Set.mem_ofPred_eq]

def flatSlice (t : ℝ) (L : Probe) : Set Columns :=
  {q | ∃ x : Frame ℝ, columns x = q ∧ calibrates L x ∧ F t x = 0}

theorem joint_level (ht : 0 < t) (hz : OnTorus z) (h : calibrates L z) :
    ∃ H : Columns → (E × Four) × Four,
      (∀ᶠ q in 𝓝 (columns z), ContDiffAt ℝ ∞ H q ∧ (H q = 0 ↔ q ∈ flatSlice t L)) ∧
      (∀ q, q ∈ slice L ↔ (H q).1.1 = 0 ∧ (H q).2 = 0) ∧
      Function.Surjective (fderiv ℝ H (columns z)) ∧
      LinearMap.ker (fderiv ℝ H (columns z)).toLinearMap = sliceKernel L (torusSpace z) := by
  obtain ⟨m, hm, hp, hu, hv⟩ := hz
  have hz : OnTorus z := ⟨m,hm,hp,hu,hv⟩
  have hd := (denominator_pos _ z.hp).ne'
  let G := levelEquations z.p m
  have g : ContDiffAt ℝ ∞ G (columns z) := level_smooth z.p m hd
  refine ⟨_, ?_, ?_, slice_equations h g (level_surjective hm hp hu hv)
    (level_kernel hm hp hu hv) (basisRate_mem_torusSpace hz)⟩
  · have hu' : ContinuousAt (fun q : Columns ↦ denominator q.1) (columns z) := by
      unfold denominator dot
      fun_prop
    filter_upwards [visible_near hm hp hu hv, hu'.eventually_ne hd] with q hq hdq
    have hg : ContDiffAt ℝ ∞ G q := level_smooth z.p m hdq
    refine ⟨hg.prodMk ((rows L).contDiff.contDiffAt.sub contDiffAt_const), ?_⟩
    change (G q, rows L q - (1,0,0,1)) = (0,0) ↔ _
    rw [Prod.mk.injEq, sub_eq_zero]
    constructor
    · rintro ⟨e,hr⟩
      have hi := rows_independent hr
      obtain ⟨x,rfl,hx⟩ := (level_zero_iff z.hp hm hp hi hq).mp e
      exact ⟨x, rfl, rows_identity.mp hr, (curvature_zero_iff ht _).mpr
        ((background_zero_iff_torus _).mp hx)⟩
    · rintro ⟨x,rfl,hx,e⟩
      exact ⟨(level_zero_iff z.hp hm hp x.independent hq).mpr
        ⟨x,rfl,(background_zero_iff_torus _).mpr ((curvature_zero_iff ht _).mp e)⟩,
        calibrated_rows hx⟩
  · intro q
    exact and_congr_right' sub_eq_zero.symm

theorem slice_dimensions (ht : 0 < t) (hz : OnTorus z) (h : calibrates L z) :
    Module.finrank ℝ (sliceKernel L (frameSpace z)) = 8 ∧
      Module.finrank ℝ (sliceKernel L (torusSpace z)) = 4 := by
  obtain ⟨G, _, gs, gk⟩ := regular_slice h
  obtain ⟨H, _, _, hs, hk⟩ := joint_level ht hz h
  rw [← gk, ← hk]
  have g := (fderiv ℝ G (columns z)).toLinearMap.finrank_range_add_finrank_ker
  have k := (fderiv ℝ H (columns z)).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr gs, finrank_top] at g
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at k
  norm_num [Columns, Four, E, V6, V3, Module.finrank_prod] at g k
  omega

end Hopf.Ambient.Cheeger.Parametric
