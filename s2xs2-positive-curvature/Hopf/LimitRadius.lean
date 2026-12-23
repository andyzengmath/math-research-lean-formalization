import Hopf.LimitLength
import Hopf.LimitLog
import Hopf.LimitBounds

/-!
# Radial length inside a logarithm chart
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

/-- Squared radial distance, using the smooth local inverse based at x. -/
def square (t : ℝ) (L : E → E → E) (x y : E) : ℝ := metric t x (L x y) (L x y)

variable {t a b : ℝ} {p x y z : E} {L : E → E → E}

theorem tangent_deriv (hp : unitSphereProduct p) {c : ℝ → E} {s : ℝ}
    (hc : ∀ᶠ u in 𝓝 s, tangentAt p (c u)) (hd : DifferentiableAt ℝ c s) :
    tangentAt p (deriv c s) := by
  have h : proj p ∘ c =ᶠ[𝓝 s] c := hc.mono fun _ hu ↦ proj_eq hu
  have d := ((proj p).hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt).deriv
  rw [h.deriv_eq] at d
  exact d.symm ▸ proj_tangent hp (deriv c s)

theorem geodesic_piece (ht : 0 ≤ t) (hp : unitSphereProduct p) {v : E}
    (hv : tangentAt p v) : Piece (metric t) p (shoot t p v) (Real.sqrt (metric t p v v)) := by
  refine ⟨Real.sqrt_nonneg _,fun s ↦ shoot t p (s • v),by simp,by simp,?_,?_,?_⟩
  · intro s
    dsimp only
    rw [shoot_tangent ht hv]
    exact flow_unit _ _ _ _ hp
  · exact fun s ↦ (shoot_velocity ht hp hv s).differentiableAt
  · intro s _
    have h : 0 ≤ metric t p v v := by
      by_cases h : v = 0
      · simp [h]
      exact (metric_pos ht p v h).le
    rw [Real.sq_sqrt h]
    exact (shoot_speed ht hp hv s).le

private def Regular (t : ℝ) (L : E → E → E) (x y : E) : Prop :=
  ContDiffAt ℝ ∞ (Function.uncurry L) (x,y) ∧
    ∀ᶠ z in 𝓝 y, unitSphereProduct z → tangentAt x (L x z) ∧ shoot t x (L x z) = z

private theorem LogAt.regular (h : LogAt t p L) (ht : 0 ≤ t) :
    ∀ᶠ z : E × E in 𝓝 (p,p), unitSphereProduct z.1 → Regular t L z.1 z.2 := by
  filter_upwards [h.smooth, (h.tangent ht).eventually_nhds, h.right.eventually_nhds]
    with z hs hu hr
  intro hx
  refine ⟨hs,?_⟩
  have hy : Tendsto (fun w : E ↦ (z.1,w)) (𝓝 z.2) (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hy.eventually hu,hy.eventually hr] with w hw he
  exact fun k ↦ ⟨hw hx k,he⟩

private theorem piece_radius (ht : 0 ≤ t) (hx : unitSphereProduct x)
    {r : ℝ} (hr : 0 ≤ r) {c : ℝ → E} (hc : ∀ s, unitSphereProduct (c s))
    (hd : Differentiable ℝ c)
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, metric t (c s) (deriv c s) (deriv c s) ≤ r^2)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, Regular t L x (c s)) :
    Real.sqrt (square t L x (c 1)) ≤ Real.sqrt (square t L x (c 0)) + r := by
  let w := L x ∘ c
  have dw (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℝ w s :=
    ((h s hs).1.differentiableAt (by simp)).comp s
      (f := fun a ↦ (x,c a)) ((differentiableAt_const x).prodMk (hd s))
  have he (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∀ᶠ a in 𝓝 s, tangentAt x (w a) ∧ shoot t x (w a) = c a := by
    filter_upwards [(hd s).continuousAt.eventually (h s hs).2] with a ha using ha (hc a)
  have h₁ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      tangentAt x (w s) ∧ tangentAt x (deriv w s) :=
    ⟨(he s hs).self_of_nhds.1, tangent_deriv hx ((he s hs).mono fun _ h ↦ h.1) (dw s hs)⟩
  have h₂ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      let v := fderiv ℝ (shoot t x) (w s) (deriv w s)
      metric t (shoot t x (w s)) v v ≤ r^2 := by
    have eq : shoot t x ∘ w =ᶠ[𝓝 s] c := (he s hs).mono fun _ h ↦ h.2
    have hf : ContDiffAt ℝ ∞ (shoot t x) (w s) := shoot_smooth ht contDiffAt_const contDiffAt_id
    have e := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (dw s hs).hasDerivAt
    dsimp only
    rw [← e.deriv, eq.deriv_eq, (he s hs).self_of_nhds.2]
    exact hg s hs
  simpa only [Real.sqrt_sq hr] using! radial_triangle ht hx (sq_nonneg r) dw h₁ h₂

private theorem trip_radius (ht : 0 ≤ t) (hb : Bounds (metric t) a b)
    (hx : unitSphereProduct x) {R r : ℝ}
    (hu : ∀ q, dist p q < R → Regular t L x q)
    (h : Trip (metric t) y z r) (he : a * dist p y + r < a * R) :
    Real.sqrt (square t L x z) ≤ Real.sqrt (square t L x y) + r := by
  have ha := hb.low
  induction h with
  | piece hp =>
    obtain ⟨hr,c,rfl,rfl,hc,hd,hg⟩ := hp
    apply piece_radius ht hx hr hc hd hg
    intro s hs
    apply hu
    apply (mul_lt_mul_iff_right₀ ha).mp
    exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (dist_triangle p (c 0) _) ha.le).trans
      (by rw [mul_add]; exact add_le_add le_rfl (hb.motion hr hc hd hg s hs))) he
  | @join y w z r s h₁ h₂ i j =>
    have eh : a * dist p y + r < a * R :=
      lt_of_le_of_lt (by linarith only [h₂.nonneg] : a * dist p y + r ≤ a * dist p y + (r+s)) he
    have eq : a * dist p w + s < a * R := by
      have h := mul_le_mul_of_nonneg_left (dist_triangle p y w) ha.le
      rw [mul_add] at h
      linarith only [he,h,hb.chord h₁]
    rw [← add_assoc]
    exact (j eq).trans (add_le_add (i eh) le_rfl)

theorem LogAt.squared_distance (h : LogAt t p L) (ht : 0 ≤ t)
    (hb : Bounds (metric t) a b) :
    ∀ᶠ z : E × E in 𝓝 (p,p), unitSphereProduct z.1 → unitSphereProduct z.2 →
      distance (metric t) z.1 z.2 ^ 2 = square t L z.1 z.2 := by
  obtain ⟨R,hR,hr⟩ := Metric.eventually_nhds_iff.mp (h.regular ht)
  have hf : ContinuousAt (fun z : E × E ↦ square t L z.1 z.2) (p,p) := by
    have hu := h.smooth.self_of_nhds
    exact (((smooth_metric contDiffAt_const contDiffAt_fst ht).clm_apply hu).clm_apply
      hu).continuousAt
  have hs : ContinuousAt (fun z : E × E ↦ a * dist p z.1 +
      Real.sqrt (square t L z.1 z.2)) (p,p) :=
    (continuousAt_const.mul (continuousAt_const.dist continuousAt_fst)).add hf.sqrt
  have he : a * dist p p + Real.sqrt (square t L p p) < a * R := by
    simpa [square,h.zero] using mul_pos hb.low hR
  filter_upwards [continuousAt_fst.eventually h.diagonal,
    hs.eventually (gt_mem_nhds he), h.tangent ht, h.right] with z hz hl htan hr₁
  rcases z with ⟨x,y⟩
  intro hx hy
  change a * dist p x + Real.sqrt (square t L x y) < a * R at hl
  have hxy := geodesic_piece ht hx (htan hx hy)
  rw [hr₁] at hxy
  have le : distance (metric t) x y ≤ Real.sqrt (square t L x y) :=
    (Trip.piece hxy).distance_le
  have ge : Real.sqrt (square t L x y) ≤ distance (metric t) x y := by
    apply hb.joined.le_distance hx hy
    intro r hq
    by_contra! lt
    have hi : a * dist p x + r < a * R := (add_lt_add_right lt _).trans hl
    have hu (q : E) (e : dist p q < R) : Regular t L x q := by
      apply hr (y := (x,q)) _ hx
      rw [Prod.dist_eq, max_lt_iff, dist_comm q]
      refine ⟨?_,e⟩
      rw [dist_comm]
      exact (mul_lt_mul_iff_right₀ hb.low).mp
        (lt_of_le_of_lt (le_add_of_nonneg_right hq.nonneg) hi)
    have l := trip_radius ht hb hx hu hq hi
    have en : square t L x x = 0 := by simp [square,show L x x = 0 from hz]
    exact lt.not_ge (by simpa only [en,Real.sqrt_zero,zero_add] using l)
  change distance (metric t) x y ^ 2 = square t L x y
  rw [le_antisymm le ge,Real.sq_sqrt]
  by_cases eq : L x y = 0
  · simp [square,eq]
  exact (metric_pos ht x _ eq).le

end Hopf.Ambient.Cheeger.Parametric.Comparison
