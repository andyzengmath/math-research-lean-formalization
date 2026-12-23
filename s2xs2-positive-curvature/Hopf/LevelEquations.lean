import Hopf.SphereEquations
import Hopf.FrameDimension

/-!
# Differential of the local equations of the flat locus

We use six equations for the sphere points and their tangent vectors and
four scalar components of the lifted area triple. The last four can vary
arbitrarily along actual frame curves through any background zero.
-/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Cheeger

attribute [local irreducible] flags encode frameSpeed sec areaX areaY areaRot

def levelEquations (p : E) (m : Vec) (q : Columns) : E × Four :=
  (sphereEquations q, screen p m (flagAreas (encode q).2.1 (encode q).2.2))

theorem level_frame (p : E) (m : Vec) (x : Frame ℝ) :
    levelEquations p m (columns x) = (0, screen p m (areaTriple x)) := by
  have e : encode (columns x) = angularColumns x := by
    unfold encode angularColumns columns
    rfl
  have h : sphereEquations (columns x) = 0 :=
    (sphereEquations_zero _).mpr ⟨x.hp, x.hu, x.hv⟩
  rw [levelEquations, h, e, areas_eq_flags]
  rfl

private theorem flagAreas_smooth {q : Columns} {a b : Columns → E}
    (ha : ContDiffAt ℝ ∞ a q) (hb : ContDiffAt ℝ ∞ b q) :
    ContDiffAt ℝ ∞ (fun s ↦ flagAreas (a s) (b s)) q := by
  have h := smooth_cross (ha.fst.add ha.snd) (hb.fst.add hb.snd)
  have hk : ContDiffAt ℝ ∞ (fun _ : Columns ↦ (1/4 : ℝ)) q := contDiffAt_const
  exact ((smooth_cross ha.fst hb.fst).prodMk (smooth_cross ha.snd hb.snd)).prodMk (hk.smul h)

theorem level_smooth (p : E) (m : Vec) {q : Columns} (hd : denominator q.1 ≠ 0) :
    ContDiffAt ℝ ∞ (levelEquations p m) q := by
  have h := encode_smooth q hd
  let L := LinearMap.toContinuousLinearMap (screen p m)
  exact (sphereEquations_smooth q).prodMk
    (L.contDiff.contDiffAt.comp q (flagAreas_smooth h.snd.fst h.snd.snd))

theorem level_first (p : E) (m : Vec) (z : Frame ℝ) (w : Columns) :
    (fderiv ℝ (levelEquations p m) (columns z) w).1 =
      fderiv ℝ sphereEquations (columns z) w := by
  let c := columns z
  have h := ((level_smooth p m (q := c) (denominator_pos _ z.hp).ne').differentiableAt
    (by simp)).hasFDerivAt
  have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := levelEquations p m c)).comp c h
  have eq : Prod.fst ∘ levelEquations p m = sphereEquations := rfl
  rw [eq] at h₁
  rw [h₁.fderiv]
  rfl

theorem level_along_frame (p : E) (m : Vec) {x : ℝ → Frame ℝ} (hx : FrameCurve x) :
    fderiv ℝ (levelEquations p m) (columns (x 0)) (frameSpeed x) =
      (0, screen p m (areaSpeed x)) := by
  have hd := (denominator_pos _ (x 0).hp).ne'
  have h := (level_smooth p m (q := columns (x 0)) hd).differentiableAt (by simp)
  have hc := ((columns_smooth_iff x).mpr hx).differentiableAt (by simp)
  have h₁ := h.hasFDerivAt.comp_hasDerivAt 0 hc.hasDerivAt
  obtain ⟨a, b, c⟩ := areas_smooth hx
  have hs : ContDiffAt ℝ ∞ (fun s ↦ areaTriple (x s)) 0 := (a.prodMk b).prodMk c
  let L := LinearMap.toContinuousLinearMap (screen p m)
  have d := L.hasFDerivAt.comp_hasDerivAt 0 (hs.differentiableAt (by simp)).hasDerivAt
  have h₂ : HasDerivAt (fun s ↦ ((0 : E), screen p m (areaTriple (x s))))
      (0, screen p m (areaSpeed x)) 0 := (hasDerivAt_const (0 : ℝ) (0 : E)).prodMk d
  simp only [Function.comp_def, level_frame] at h₁
  rw [frameSpeed]
  exact h₁.unique h₂

/-- Surjectivity on the full ambient space of eighteen real coordinates. -/
theorem level_surjective {z : Frame ℝ} {m : Vec} (hm : dot m m = 1) (hp : aligned m z.p)
    (hu : aligned m z.u) (hv : aligned m z.v) :
    Function.Surjective (fderiv ℝ (levelEquations z.p m) (columns z)) := by
  let D := fderiv ℝ (levelEquations z.p m) (columns z)
  have ht (t : Four) : ∃ v, D v = (0, t) := by
    have mem := LinearMap.mem_range_self (transverseMap z.p m) t
    have ha := (transverseMap_range z.hp hm hp _).mp mem
    obtain ⟨x, hx, h, e⟩ := (areaSpeed_range hm hp hu hv _).mpr ha
    have hr := level_along_frame z.p m hx
    rw [h, e, screen_left_inverse z.hp hm hp t] at hr
    exact ⟨frameSpeed x, hr⟩
  rintro ⟨u, t⟩
  obtain ⟨w, hw⟩ := sphereEquations_surjective z u
  have h : (D w).1 = u := (level_first z.p m z w).trans hw
  obtain ⟨v, he⟩ := ht (t - (D w).2)
  refine ⟨w+v, ?_⟩
  change D (w+v) = _
  rw [map_add, he]
  exact Prod.ext ((add_zero _).trans h) (add_sub_cancel _ _)

/-- A single fixed screen may be used at every flat frame where the derivative is onto. -/
theorem level_kernel_of_surjective (p : E) (m : Vec) {z : Frame ℝ} (hz : OnTorus z)
    (hs : Function.Surjective (fderiv ℝ (levelEquations p m) (columns z))) :
    LinearMap.ker (fderiv ℝ (levelEquations p m) (columns z)).toLinearMap =
      torusSpace z := by
  let D := (fderiv ℝ (levelEquations p m) (columns z)).toLinearMap
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro w hw
    obtain ⟨x, hx, h, f, hf⟩ := (mem_torusSpace hz w).mp hw
    have e := (areaSpeed_zero_iff_torusVelocity hx (hf 0)).mpr ⟨x, hx, rfl, rfl, hf⟩
    have k := level_along_frame p m hx
    rw [h, f, e, map_zero] at k
    exact LinearMap.mem_ker.mpr k
  · have h := D.finrank_range_add_finrank_ker
    have onto : Function.Surjective D := hs
    rw [LinearMap.range_eq_top.mpr onto, finrank_top] at h
    have a : Module.finrank ℝ (E × Four) = 10 := by
      norm_num [E, V6, V3, Four, Module.finrank_prod]
    have b : Module.finrank ℝ Columns = 18 := by
      norm_num [Columns, E, V6, V3, Module.finrank_prod]
    rw [a, b] at h
    rw [finrank_torusSpace hz]
    exact (Nat.add_left_cancel (n := 10) h).symm

theorem level_kernel {z : Frame ℝ} {m : Vec} (hm : dot m m = 1) (hp : aligned m z.p)
    (hu : aligned m z.u) (hv : aligned m z.v) :
    LinearMap.ker (fderiv ℝ (levelEquations z.p m) (columns z)).toLinearMap =
      torusSpace z :=
  level_kernel_of_surjective z.p m ⟨m,hm,hp,hu,hv⟩ (level_surjective hm hp hu hv)

end Hopf.Ambient.Cheeger
