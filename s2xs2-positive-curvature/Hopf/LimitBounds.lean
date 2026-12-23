import Hopf.LimitDistance
import Hopf.LimitArcs
import Hopf.CheegerSubmersion

/-!
# Comparison with ambient chords
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

variable {x y z : E} {a b r : ℝ} {G : E → Form}

/-- A global comparison in the ambient product norm, only on tangent vectors. -/
structure Bounds (G : E → Form) (a b : ℝ) : Prop where
  low : 0 < a
  high : 0 < b
  pair : ∀ p, unitSphereProduct p → ∀ v, tangentAt p v →
    (a * ‖v‖)^2 ≤ G p v v ∧ G p v v ≤ (b * ‖v‖)^2

theorem curve_tangent {c : ℝ → E} {v : E} {s : ℝ}
    (hc : ∀ᶠ u in 𝓝 s, unitSphereProduct (c u)) (hd : HasDerivAt c v s) :
    tangentAt (c s) v := by
  let f (u : ℝ) := c (u + s)
  have h : HasDerivAt f v 0 := HasDerivAt.comp_add_const 0 s (by simpa using hd)
  have he : ∀ᶠ u in 𝓝 (0 : ℝ), unitSphereProduct (f u) :=
    ((continuousAt_id.add continuousAt_const).tendsto (x := (0 : ℝ))).eventually
      (show ∀ᶠ u in 𝓝 (0+s), unitSphereProduct (c u) by simpa)
  have h₁ {q : ℝ → Vec} {w : Vec} (hq : HasDerivAt q w 0)
      (eq : ∀ᶠ u in 𝓝 0, dot (q u) (q u) = 1) : dot (q 0) w = 0 := by
    have dh : HasDerivAt (fun u ↦ dot (q u) (q u)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq eq
    have e := (derivDot hq hq).unique dh
    rw [dot_comm w] at e
    linarith
  have hw : tangentAt (f 0) v := ⟨h₁ (derivFst h) (he.mono fun _ k ↦ k.1),
    h₁ (derivSnd h) (he.mono fun _ k ↦ k.2)⟩
  simpa [f] using hw

theorem Bounds.motion (h : Bounds G a b) {c : ℝ → E} (hr : 0 ≤ r)
    (hc : ∀ s, unitSphereProduct (c s)) (hd : Differentiable ℝ c)
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, G (c s) (deriv c s) (deriv c s) ≤ r^2)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : a * dist (c 0) (c s) ≤ r := by
  have ha := h.low
  have hn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖deriv c t‖ ≤ r / a := by
    have hu := curve_tangent (Eventually.of_forall hc) (hd t).hasDerivAt
    exact (le_div_iff₀' ha).mpr ((sq_le_sq₀ (by positivity) hr).mp
      ((h.pair _ (hc t) _ hu).1.trans (hg t ht)))
  have he := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ hd t) hn
    (convex_Icc _ _) (left_mem_Icc.mpr zero_le_one) hs
  rw [sub_zero, Real.norm_of_nonneg hs.1] at he
  rw [dist_comm, dist_eq_norm]
  exact (le_div_iff₀' ha).mp (he.trans (mul_le_of_le_one_right (by positivity) hs.2))

theorem Bounds.chord (h : Bounds G a b) (ht : Trip G x y r) : a * dist x y ≤ r := by
  induction ht with
  | piece hp =>
    obtain ⟨hr,c,rfl,rfl,hc,hd,hg⟩ := hp
    exact h.motion hr hc hd hg 1 (right_mem_Icc.mpr zero_le_one)
  | join _ _ h₁ h₂ =>
    exact (mul_le_mul_of_nonneg_left (dist_triangle _ _ _) h.low.le).trans
      (by rw [mul_add]; exact add_le_add h₁ h₂)

theorem Bounds.paths (h : Bounds G a b) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y, unitSphereProduct x → unitSphereProduct y →
      Trip G x y (K * dist x y) := by
  obtain ⟨K,hK,hc⟩ := sphere_arcs
  have hb := h.high
  refine ⟨b*K,mul_pos hb hK,fun x y hx hy ↦ ?_⟩
  obtain ⟨c,rfl,rfl,hq,hd,he⟩ := hc x y hx hy
  refine .piece ⟨by positivity,c,rfl,rfl,hq,hd,fun s _ ↦ ?_⟩
  have hu := curve_tangent (Eventually.of_forall hq) (hd s).hasDerivAt
  refine (h.pair _ (hq s) _ hu).2.trans ?_
  rw [mul_assoc]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (he s) hb.le) _

theorem Bounds.joined (h : Bounds G a b) : Joined G := by
  obtain ⟨_,_,hp⟩ := h.paths
  exact fun x y hx hy ↦ ⟨_,hp x y hx hy⟩

theorem Bounds.dist_le (h : Bounds G a b) (hx : unitSphereProduct x)
    (hy : unitSphereProduct y) : a * dist x y ≤ distance G x y :=
  h.joined.le_distance hx hy (fun _ u ↦ h.chord u)

theorem Bounds.distance_le (h : Bounds G a b) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y, unitSphereProduct x → unitSphereProduct y →
      distance G x y ≤ K * dist x y := by
  obtain ⟨K,hK,h₁⟩ := h.paths
  exact ⟨K,hK,fun x y hx hy ↦ (h₁ x y hx hy).distance_le⟩

end Hopf.Ambient.Cheeger.Parametric.Comparison
