import Hopf.TubeStationary
import Hopf.TubeRaising
import Hopf.TubeLeading

/-!
# The normal displacement and the reduced value

The averaged Hessian maps the stationary displacement to minus the center gradient.
Inverting this map near time zero leaves a smooth factor multiplying the time square.
The weighted Hessian then gives the leading quartic coefficient.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Tube

variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : (B × ℝ) × V → ℝ} {x : B} {s : B × ℝ → V}
  {a : B → V → ℝ} {c : B → ℝ}

theorem motion_leading (hf : SmoothNear f ((x,0),0)) (hs : SmoothNear s (x,0))
    (hz : ∀ᶠ y in 𝓝 x, s (y,0) = 0)
    (hp : PosHess (fun w ↦ f ((x,0),w)) 0)
    (hc : ∀ᶠ q in 𝓝 (x,(0 : ℝ)), gradient f (q,s q) = 0)
    (hg : Leading (fun p ↦ gradient f (p,0)) 2 (fun y ↦ fderiv ℝ (a y) 0) x) :
    Leading s 2 (fun y ↦ response (fun w ↦ f ((y,0),w)) (a y)) x := by
  obtain ⟨G,hG,he,h0⟩ := hg
  let A := meanForm f s (fun _ ↦ 1)
  have ha : SmoothNear A (x,0) := meanForm_smooth hf hs hz.self_of_nhds contDiff_const
  have hi : (A (x,0)).IsInvertible := by
    dsimp only [A]
    rw [meanForm_center f hz.self_of_nhds]
    exact hp.invertible
  have hu := ha.self_of_nhds.continuousAt.eventually hi.eventually_nhds
  let U := fun p ↦ -((A p).inverse (G p))
  refine ⟨U,?_,?_,?_⟩
  · filter_upwards [ha,hu,hG] with p hd hi' hg'
    exact ((hi'.contDiffAt_map_inverse.comp p hd).clm_apply hg').neg
  · have hm := stationary_identities hf hs.self_of_nhds.continuousAt hz.self_of_nhds hc
    filter_upwards [he,hm,hu] with p hgp hh hip
    change s p = p.2 ^ 2 • -((A p).inverse (G p))
    have eq : A p (s p) = -(p.2 ^ 2 • G p) := hh.1.trans (congrArg Neg.neg hgp)
    rw [← hip.inverse_apply_self (s p),eq,map_neg,map_smul,smul_neg]
  · filter_upwards [h0,hz] with y hy hv
    dsimp only [U,A,response]
    rw [meanForm_center f hv,hy]
    rfl

omit [FiniteDimensional ℝ V] in
private theorem scale_form (A : Form V) (v : V) (t : ℝ) :
    A (t^2 • v) (t^2 • v) = t^4 * A v v := by
  rw [map_smul A]
  change t^2 • (A v (t^2 • v)) = _
  rw [map_smul (A v), smul_eq_mul, smul_eq_mul]
  ring

theorem reduced_leading (hf : SmoothNear f ((x,0),0)) (hs : SmoothNear s (x,0))
    (hz : ∀ᶠ y in 𝓝 x, s (y,0) = 0)
    (hp : ∀ᶠ y in 𝓝 x, PosHess (fun w ↦ f ((y,0),w)) 0)
    (hc : ∀ᶠ q in 𝓝 (x,(0 : ℝ)), gradient f (q,s q) = 0)
    (ha : Leading (fun p ↦ f (p,0)) 4 c x)
    (hu : Leading s 2 (fun y ↦ response (fun w ↦ f ((y,0),w)) (a y)) x) :
    Leading (fun p ↦ f (p,s p)) 4
      (fun y ↦ coefficient (fun w ↦ f ((y,0),w)) (a y) (c y)) x := by
  obtain ⟨C,hC,he,h0⟩ := ha
  obtain ⟨U,hU,hsu,hu0⟩ := hu
  let D := meanForm f s id
  have hd : SmoothNear D (x,0) := meanForm_smooth hf hs hz.self_of_nhds contDiff_id
  refine ⟨fun p ↦ C p - D p (U p) (U p),?_,?_,?_⟩
  · filter_upwards [hC,hU,hd] with p hv hw hk
    exact hv.sub ((hk.clm_apply hw).clm_apply hw)
  · have hm := stationary_identities hf hs.self_of_nhds.continuousAt hz.self_of_nhds hc
    filter_upwards [he,hsu,hm] with p hcp hsp hh
    change f (p,s p) = p.2^4 • (C p - D p (U p) (U p))
    rw [hh.2,hcp,hsp,scale_form,smul_eq_mul,smul_eq_mul,mul_sub]
  · filter_upwards [h0,hz,hu0,hp] with y hy hv hu' hp'
    dsimp only [D]
    rw [meanForm_half f hv,hy,hu']
    exact coefficient_hessian hp' _ _

end Hopf.Tube
