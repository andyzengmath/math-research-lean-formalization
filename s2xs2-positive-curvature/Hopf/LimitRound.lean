import Hopf.LimitMultiplicity
import Hopf.CheegerReflection

/-! # Multiplicity for the round product by independent reflection of the second sphere -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

private theorem round_flat {P : Plane} (hf : Flat P) : curvature 0 P = 0 := by
  let x := representative P
  have hc : ContinuousAt (fun t : ℝ ↦ curvature t P) 0 :=
    continuousAt_const.mul
      (smooth_value (p := fun _ : ℝ ↦ x.p) (u := fun _ ↦ x.u) (v := fun _ ↦ x.v)
        contDiffAt_id contDiffAt_const contDiffAt_const contDiffAt_const
        (le_refl 0) x.independent).continuousAt
  have hz : (fun t : ℝ ↦ curvature t P) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (plane_zero_iff ht P).mpr hf
  exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' hz.symm)

private theorem diagonal_round {p : E} (hp : unitSphereProduct p) (hd : Diagonal p) :
    Multiple 0 p := by
  obtain ⟨P,Q,hP,hQ,hne,h₁,h₂⟩ := (multiple_pos zero_lt_one hp).mpr hd
  exact ⟨P,Q,hP,hQ,hne,round_flat ((plane_zero_iff zero_lt_one P).mp h₁),
    round_flat ((plane_zero_iff zero_lt_one Q).mp h₂)⟩

/-- Two unit points are exchanged by an orthogonal involution. -/
private theorem exchange {x y : Vec} (hx : dot x x = 1) (hy : dot y y = 1) :
    ∃ L : Vec →L[ℝ] Vec, (∀ a b, dot (L a) (L b) = dot a b) ∧
      Function.Involutive L ∧ L x = y := by
  by_cases h : x = y
  · exact ⟨ContinuousLinearMap.id ℝ _, fun _ _ ↦ rfl, fun _ ↦ rfl, h⟩
  let w := x - y
  let s := Real.sqrt (dot w w)
  let m := s⁻¹ • w
  have hw : 0 < dot w w := lt_of_le_of_ne (dot_self_nonneg w)
    (fun e ↦ h (sub_eq_zero.mp ((dot_zero_iff w).mp e.symm)))
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  have hsq : s^2 = dot w w := Real.sq_sqrt hw.le
  have smul_r (r : ℝ) (a b : Vec) : dot a (r • b) = r * dot a b := dot_scale_right r a b
  have smul_l (r : ℝ) (a b : Vec) : dot (r • a) b = r * dot a b := by
    rw [dot_comm, smul_r, dot_comm b a]
  have hm : dot m m = 1 := by
    change dot (s⁻¹ • w) (s⁻¹ • w) = 1
    rw [smul_l, smul_r, ← hsq]
    field_simp
  refine ⟨reflect3 m, ?_, ?_, ?_⟩
  · intro a b
    have e := dot6_reflect hm (a,0) (b,0)
    change dot (reflect3 m a) (reflect3 m b) + dot (reflect3 m 0) (reflect3 m 0) =
      dot a b + dot 0 0 at e
    simpa only [map_zero, add_left_inj] using e
  · intro a
    exact congrArg Prod.fst (reflect_involutive hm (a,0))
  · have hwx : 2 * dot w x = dot w w := by
      dsimp [w, dot] at *
      nlinarith only [hx,hy]
    have hc : 2 * (s⁻¹ * dot w x) * s⁻¹ = 1 := by
      field_simp
      nlinarith only [hwx, hsq]
    rw [reflect3_apply]
    change x - (2 * dot (s⁻¹ • w) x) • (s⁻¹ • w) = y
    rw [smul_l, smul_smul, hc, one_smul]
    exact sub_sub_cancel x y

private def secondMap (L : Vec →L[ℝ] Vec) : E →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ Vec).prodMap L

private theorem second_involutive {L : Vec →L[ℝ] Vec} (hL : Function.Involutive L) :
    Function.Involutive (secondMap L) :=
  fun p ↦ Prod.ext rfl (hL p.2)

private theorem centered_second {L : Vec →L[ℝ] Vec} (h : ∀ a b, dot (L a) (L b) = dot a b)
    (p z u v : E) :
    centered 0 (secondMap L p) (secondMap L z) (secondMap L u) (secondMap L v) =
      centered 0 p z u v := by
  let R := secondMap L
  have orth (a b : E) : dot6 (R a) (R b) = dot6 a b := congrArg (dot a.1 b.1 + ·) (h _ _)
  have rad (a b : E) : radial (R a) (R b) = R (radial a b) :=
    Prod.ext rfl (show dot (L a.2) (L b.2) • L a.2 = L (dot a.2 b.2 • a.2) by rw [h, map_smul])
  have pr (a b : E) : proj (R a) (R b) = R (proj a b) := by
    rw [proj_apply, proj_apply, rad, map_sub]
  have ch (a b : E) : chart (R a) (R b) = R (chart a b) := by
    refine Prod.ext rfl ?_
    change chart3 (L a.2) (L b.2) = L (chart3 a.2 b.2)
    simp only [chart3, h, map_add, map_smul]
  have hd (a b : E) : DifferentiableAt ℝ (chart a) b :=
    (smooth_chart (p := fun _ ↦ a) contDiffAt_const (z := id) contDiffAt_id).differentiableAt
      (by simp)
  have vel (a b c : E) : velocity (R a) (R b) (R c) = R (velocity a b c) := by
    have eq : chart (R a) ∘ R = R ∘ chart a := funext (ch a)
    have d := congrArg (fun f : E → E ↦ fderiv ℝ f (proj a b)) eq
    rw [fderiv_comp _ (hd _ _) R.differentiableAt, fderiv_comp _ R.differentiableAt (hd _ _),
      R.fderiv, R.fderiv] at d
    simpa only [velocity, ContinuousLinearMap.comp_apply, pr] using DFunLike.congr_fun d (proj a c)
  change centered 0 (R p) (R z) (R u) (R v) = _
  simp only [centered_apply, metric_zero, vel, rad, orth]

private def transform {L : Vec →L[ℝ] Vec} (h : ∀ a b, dot (L a) (L b) = dot a b)
    (hL : Function.Involutive L) (x : Frame ℝ) : Frame ℝ where
  p := secondMap L x.p
  u := secondMap L x.u
  v := secondMap L x.v
  hp := ⟨x.hp.1, (h _ _).trans x.hp.2⟩
  hu := ⟨x.hu.1, (h _ _).trans x.hu.2⟩
  hv := ⟨x.hv.1, (h _ _).trans x.hv.2⟩
  independent a b hab := by
    apply x.independent a b
    change a • x.u + b • x.v = 0
    apply (second_involutive hL).injective
    rw [map_add, map_smul, map_smul, map_zero]
    exact hab

private theorem transform_value {L : Vec →L[ℝ] Vec} (h : ∀ a b, dot (L a) (L b) = dot a b)
    (hL : Function.Involutive L) (x : Frame ℝ) : F 0 (transform h hL x) = F 0 x := by
  let R := secondMap L
  let H := centered 0 x.p
  let K := centered 0 (R x.p)
  have pull (z a b : E) : K (R z) (R a) (R b) = H z a b := centered_second h x.p z a b
  have num := curvNum_linear_pullback R pull (centered_smooth le_rfl _) (centered_smooth le_rfl _)
    (second_involutive hL) (centered_pos le_rfl _).invertible x.u x.v
  have at_zero (a b : E) : K 0 (R a) (R b) = H 0 a b := by simpa only [map_zero] using pull 0 a b
  change 2 * (curvNum (K 0) (fderiv ℝ (fderiv ℝ K) 0) (gamma K 0) (R x.u) (R x.v) /
    areaSq (K 0) (R x.u) (R x.v)) =
    2 * (curvNum (H 0) (fderiv ℝ (fderiv ℝ H) 0) (gamma H 0) x.u x.v / areaSq (H 0) x.u x.v)
  simp only [num, areaSq, at_zero]

private theorem transform_multiple {L : Vec →L[ℝ] Vec} (h : ∀ a b, dot (L a) (L b) = dot a b)
    (hL : Function.Involutive L) {p : E} : Multiple 0 p → Multiple 0 (secondMap L p) := by
  rintro ⟨P,Q,hP,hQ,hne,h₁,h₂⟩
  obtain ⟨x,rfl⟩ := plane_surjective P
  obtain ⟨y,rfl⟩ := plane_surjective Q
  let R := secondMap L
  let T := transform h hL
  have zero (f : Frame ℝ) (hf : curvature 0 (plane f) = 0) :
      curvature 0 (plane (T f)) = 0 := by
    rwa [curvature_plane le_rfl, transform_value, ← curvature_plane le_rfl]
  refine ⟨plane (T x), plane (T y), congrArg R hP, congrArg R hQ, ?_, zero _ h₁, zero _ h₂⟩
  intro e
  obtain ⟨_,a,b,c,d,k,hu,hv⟩ := plane_eq_iff.mp e
  apply hne
  refine plane_eq_iff.mpr ⟨hP.trans hQ.symm,a,b,c,d,k,?_,?_⟩
  · apply (second_involutive hL).injective
    simpa only [map_add, map_smul] using (show R x.u = a • R y.u + b • R y.v from hu)
  · apply (second_involutive hL).injective
    simpa only [map_add, map_smul] using (show R x.v = c • R y.u + d • R y.v from hv)

theorem multiple_zero {p : E} (hp : unitSphereProduct p) : Multiple 0 p := by
  obtain ⟨L,h,hL,he⟩ := exchange hp.1 hp.2
  have hz : Multiple 0 (p.1,p.1) := diagonal_round ⟨hp.1,hp.1⟩ (.inl rfl)
  have e : secondMap L (p.1,p.1) = p := Prod.ext rfl he
  exact e ▸ transform_multiple h hL hz

end Hopf.Ambient.Cheeger.Parametric.Comparison
