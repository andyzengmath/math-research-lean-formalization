import Hopf.CheegerSubmersion
import Hopf.FlagDifferential

/-!
# First variation along projected horizontal paths
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

private theorem deriv_swap (f : ℝ → ℝ → E)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (s : ℝ) :
    HasDerivAt (fun t ↦ deriv (fun a ↦ f a t) 0)
      (deriv (fun a ↦ deriv (f a) s) 0) s := by
  let F := Function.uncurry f
  let H := fderiv ℝ (fderiv ℝ F) (0,s)
  have hd : Differentiable ℝ F := hf.differentiable (by simp)
  have hh : Differentiable ℝ (fderiv ℝ F) :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hL (t : ℝ) : HasDerivAt (fun a : ℝ ↦ (a,t)) ((1,0) : ℝ × ℝ) 0 :=
    (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t)
  have hR (a : ℝ) : HasDerivAt (fun t : ℝ ↦ (a,t)) ((0,1) : ℝ × ℝ) s :=
    (hasDerivAt_const s a).prodMk (hasDerivAt_id' s)
  have left (t : ℝ) : deriv (fun a ↦ f a t) 0 = fderiv ℝ F (0,t) (1,0) := by
    have r := ((hd (0,t)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hL t)).deriv
    exact r
  have right (a : ℝ) : deriv (f a) s = fderiv ℝ F (a,s) (0,1) := by
    have r := ((hd (a,s)).hasFDerivAt.comp_hasDerivAt s (hR a)).deriv
    exact r
  have h₁ : HasDerivAt (fun t ↦ fderiv ℝ F (0,t) (1,0)) (H (0,1) (1,0)) s := by
    have d := (hh (0,s)).hasFDerivAt.comp_hasDerivAt s (hR 0)
    simpa [H] using d.clm_apply (hasDerivAt_const s ((1,0) : ℝ × ℝ))
  have h₂ : HasDerivAt (fun a ↦ fderiv ℝ F (a,s) (0,1)) (H (1,0) (0,1)) 0 := by
    have d := (hh (0,s)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hL s)
    simpa [H] using d.clm_apply (hasDerivAt_const (0 : ℝ) ((0,1) : ℝ × ℝ))
  simp_rw [left, right, h₂.deriv]
  exact h₁.congr_deriv (hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _)

private theorem deriv_dot₆ {p q : ℝ → E} {u v : E} {s : ℝ}
    (hp : HasDerivAt p u s) (hq : HasDerivAt q v s) :
    HasDerivAt (fun t ↦ dot6 (p t) (q t)) (dot6 u (q s) + dot6 (p s) v) s :=
  (euclidean.hasFDerivAt.comp_hasDerivAt s hp).clm_apply hq

private theorem deriv_orbit {q : ℝ → E} {b : ℝ → Vec} {dq : E} {db : Vec}
    (hq : HasDerivAt q dq 0) (hb : HasDerivAt b db 0) :
    HasDerivAt (fun a ↦ orbit (q a) (b a)) (orbit (q 0) db + orbit dq (b 0)) 0 :=
  (derivCross hb (derivFst hq)).prodMk (derivCross hb (derivSnd hq))

private theorem orbit_skew (x y : E) (b : Vec) :
    dot6 (orbit x b) y + dot6 x (orbit y b) = 0 := by
  simp [dot6, dot, orbit, cross]
  ring

private theorem add₆ (a b c : E) : dot6 a (b+c) = dot6 a b + dot6 a c :=
  dot6_add_right _ _ _

private theorem add₆_left (a b c : E) : dot6 (a+b) c = dot6 a c + dot6 b c := by
  rw [dot6_comm, add₆, dot6_comm c a, dot6_comm c b]

private theorem fixed_speed {w W : ℝ → E} {u v : E}
    (hw : HasDerivAt w u 0) (hW : HasDerivAt W v 0)
    (he : ∀ a, dot6 (w a) (w a) = dot6 (W a) (W a)) :
    dot6 (w 0) u = dot6 (W 0) v := by
  have h := deriv_dot₆ hw hw
  simp_rw [he] at h
  have e := h.unique (deriv_dot₆ hW hW)
  rw [dot6_comm u, dot6_comm v] at e
  exact (mul_left_cancel₀ (two_ne_zero (α := ℝ))) (by rwa [two_mul, two_mul])

/-- Along a family of horizontal lifts the first variation of the endpoint paired with
the horizontal velocity is the corresponding variation of the initial velocity. -/
theorem radial_pairing (X W : ℝ → ℝ → E) (b : ℝ → Vec) (p u v : E)
    (hX : ContDiff ℝ ∞ (Function.uncurry X)) (hW : ∀ s, DifferentiableAt ℝ (fun a ↦ W a s) 0)
    (hb : DifferentiableAt ℝ b 0) (hp : ∀ a, X a 0 = p)
    (hx : ∀ a s, unitSphereProduct (X a s))
    (hv : ∀ a, W a 0 + orbit p (b a) = u + a • v)
    (hvel : ∀ a s, HasDerivAt (X a) (W a s + orbit (X a s) (b a)) s)
    (hacc : ∀ s, ∃ n : E, HasDerivAt (W 0) (orbit (W 0 s) (b 0) + n) s ∧
      ∀ w, tangentAt (X 0 s) w → dot6 n w = 0)
    (hspeed : ∀ a s, dot6 (W a s) (W a s) = dot6 (W a 0) (W a 0))
    (hmom : ∀ s, orbitAdj (X 0 s) (W 0 s) = orbitAdj p (W 0 0)) :
    dot6 (W 0 1) (deriv (fun a ↦ X a 1) 0) = dot6 (W 0 0) v := by
  let D (s : ℝ) := deriv (fun a ↦ X a s) 0
  let B := deriv b 0
  let A (s : ℝ) := deriv (fun a ↦ W a s) 0
  have dc (s : ℝ) : HasDerivAt (fun a ↦ X a s) (D s) 0 :=
    ((hX.differentiable (by simp)).comp
      (show Differentiable ℝ (fun a : ℝ ↦ (a,s)) by fun_prop) 0).hasDerivAt
  have dw (s : ℝ) : HasDerivAt (fun a ↦ W a s) (A s) 0 := (hW s).hasDerivAt
  have ds (s : ℝ) : HasDerivAt D (A s + (orbit (X 0 s) B + orbit (D s) (b 0))) s := by
    have h := deriv_swap X hX s
    simp_rw [(hvel _ s).deriv] at h
    exact h.congr_deriv ((dw s).fun_add (deriv_orbit (dc s) hb.hasDerivAt)).deriv
  have vi : v = A 0 + orbit p B := by
    have dr := (dw 0).fun_add (deriv_orbit (hasDerivAt_const (0 : ℝ) p) hb.hasDerivAt)
    have d : HasDerivAt (fun a : ℝ ↦ u + a • v) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add u
    simp_rw [hv] at dr
    simpa [B, show orbit (0 : E) (b 0) = 0 by simp [orbit,cross]] using d.unique dr
  let f (s : ℝ) := dot6 (W 0 s) (D s) - s * dot6 (W 0 0) v
  have hf (s : ℝ) : HasDerivAt f 0 s := by
    obtain ⟨n,hn,hn₀⟩ := hacc s
    have hk := hn₀ (D s) (sphere_velocity (fun a ↦ hx a s) (dc s))
    have he := fixed_speed (dw s) (dw 0) (fun a ↦ hspeed a s)
    have ho : dot6 (W 0 s) (orbit (X 0 s) B) = dot6 (W 0 0) (orbit p B) := by
      rw [dot6_comm, orbit_adjoint, hmom, ← orbit_adjoint, dot6_comm]
    refine ((deriv_dot₆ hn (ds s)).sub
      ((hasDerivAt_id' s).mul_const (dot6 (W 0 0) v))).congr_deriv ?_
    rw [add₆_left, hk, add_zero, add₆, add₆, he, ho, one_mul, vi, add₆]
    linarith only [orbit_skew (W 0 s) (D s) (b 0)]
  have c := is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt)
    (fun s ↦ (hf s).deriv) 1 0
  have e : D 0 = 0 := by simp [D,hp]
  change dot6 (W 0 1) (D 1) = _
  simpa [f, e, show dot6 (W 0 0) 0 = 0 by simp [dot6, dot], sub_eq_zero] using c

end Hopf.Ambient.Cheeger.Parametric.Comparison
