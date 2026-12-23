import Hopf.Compact
import Hopf.CheegerMetric

/-!
# Compactness of controlled inverse maps on the sphere product

A single ultrafilter gives limits of both maps. A finite net upgrades convergence to
uniform convergence, so a single increasing subsequence converges in both directions.
-/

open Filter Set
open scoped Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

def MapPair (f g : E → E) : Prop :=
  ∀ p, unitSphereProduct p →
    unitSphereProduct (f p) ∧ unitSphereProduct (g p) ∧ g (f p) = p ∧ f (g p) = p

def Controlled (L : ℝ) (f : E → E) : Prop :=
  ∀ x y, unitSphereProduct x → unitSphereProduct y → dist (f x) (f y) ≤ L * dist x y

private theorem uniform_of_controlled {l : Filter ℕ} {f : ℕ → E → E} {F : E → E}
    {L : ℝ} (hL : 0 < L) (hf : ∀ i, Controlled L (f i)) (hF : Controlled L F)
    (h : ∀ x, unitSphereProduct x → Tendsto (fun i ↦ f i x) l (𝓝 (F x))) :
    TendstoUniformlyOn f F l {x | unitSphereProduct x} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨s, hs, hsfin, hcover⟩ := compact_product.finite_cover_balls
    (show 0 < ε / 3 / L by positivity)
  have centers : ∀ᶠ i in l, ∀ a ∈ s, dist (f i a) (F a) < ε / 3 :=
    (eventually_all_finite hsfin).2 fun a ha ↦
      Metric.tendsto_nhds.mp (h a (hs ha)) _ (by positivity)
  filter_upwards [centers] with i hi
  intro x hx
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hcover hx)
  have hnear : L * dist x a < ε / 3 :=
    mul_comm (dist x a) L ▸ (lt_div_iff₀ hL).mp (Metric.mem_ball.mp hxa)
  have h₁ := (hF x a hx (hs ha)).trans_lt hnear
  have h₂ := (hf i x a hx (hs ha)).trans_lt hnear
  have h₃ := hi a ha
  rw [dist_comm (f i a)] at h₃
  linarith [dist_triangle4_right (F x) (f i x) (F a) (f i a)]

private theorem controlled_ultralimit {L : ℝ} (hL : 0 < L) (u : Ultrafilter ℕ)
    (f : ℕ → E → E) (hm : ∀ i x, unitSphereProduct x → unitSphereProduct (f i x))
    (hf : ∀ i, Controlled L (f i)) :
    ∃ F : E → E, (∀ x, unitSphereProduct x → unitSphereProduct (F x)) ∧
      Controlled L F ∧ TendstoUniformlyOn f F (u : Filter ℕ) {x | unitSphereProduct x} := by
  let F := fun x ↦ limUnder (u : Filter ℕ) (fun i ↦ f i x)
  have hpoint (x : E) (hx : unitSphereProduct x) :
      unitSphereProduct (F x) ∧ Tendsto (fun i ↦ f i x) (u : Filter ℕ) (𝓝 (F x)) := by
    obtain ⟨y, hy, h⟩ := compact_product.ultrafilter_le_nhds' (u.map (fun i ↦ f i x))
      (Ultrafilter.mem_map.mpr (Eventually.of_forall fun i ↦ hm i x hx))
    have h' : Tendsto (fun i ↦ f i x) (u : Filter ℕ) (𝓝 y) := h
    rw [show F x = y from h'.limUnder_eq]
    exact ⟨hy, h'⟩
  have hF : Controlled L F := fun x y hx hy ↦
    le_of_tendsto' ((hpoint x hx).2.dist (hpoint y hy).2) (fun i ↦ hf i x y hx hy)
  exact ⟨F, fun x hx ↦ (hpoint x hx).1, hF,
    uniform_of_controlled hL hf hF (fun x hx ↦ (hpoint x hx).2)⟩

private theorem inverse_limit {l : Filter ℕ} [l.NeBot] {g : ℕ → E → E}
    {G : E → E} {x y : E} {z : ℕ → E} {L : ℝ} (hg : ∀ i, Controlled L (g i))
    (hy : unitSphereProduct y) (hz : ∀ i, unitSphereProduct (z i))
    (hinv : ∀ i, g i (z i) = x) (hlim : Tendsto z l (𝓝 y))
    (hglim : Tendsto (fun i ↦ g i y) l (𝓝 (G y))) : G y = x := by
  have bound (i : ℕ) : dist (g i y) x ≤ L * dist y (z i) := by
    rw [← hinv i]
    exact hg i y (z i) hy (hz i)
  have h := le_of_tendsto_of_tendsto' (hglim.dist (tendsto_const_nhds (x := x)))
    (tendsto_const_nhds.mul (tendsto_const_nhds.dist hlim)) bound
  simpa only [dist_self, mul_zero, dist_le_zero] using h

/-- Both sequences converge uniformly on the whole sphere product along the same subsequence. -/
theorem ascoli_uniformly {L : ℝ} (hL : 0 < L) (f g : ℕ → E → E)
    (hp : ∀ i, MapPair (f i) (g i)) (lf : ∀ i, Controlled L (f i))
    (lg : ∀ i, Controlled L (g i)) :
    ∃ (φ : ℕ → ℕ) (F G : E → E), StrictMono φ ∧ MapPair F G ∧
      Controlled L F ∧ Controlled L G ∧
      TendstoUniformlyOn (fun i ↦ f (φ i)) F atTop {x | unitSphereProduct x} ∧
      TendstoUniformlyOn (fun i ↦ g (φ i)) G atTop {x | unitSphereProduct x} := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨F, mF, lF, cF⟩ := controlled_ultralimit hL u f (fun i x hx ↦ (hp i x hx).1) lf
  obtain ⟨G, mG, lG, cG⟩ := controlled_ultralimit hL u g (fun i x hx ↦ (hp i x hx).2.1) lg
  have inv : MapPair F G := by
    intro x hx
    refine ⟨mF x hx, mG x hx, ?_, ?_⟩
    · exact inverse_limit lg (mF x hx) (fun i ↦ (hp i x hx).1) (fun i ↦ (hp i x hx).2.2.1)
        (cF.tendsto_at hx) (cG.tendsto_at (mF x hx))
    · exact inverse_limit lf (mG x hx) (fun i ↦ (hp i x hx).2.1) (fun i ↦ (hp i x hx).2.2.2)
        (cG.tendsto_at hx) (cF.tendsto_at (mG x hx))
  obtain ⟨δ, _, hpos, hδ⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have often (n : ℕ) : ∃ᶠ i in atTop,
      (∀ x, unitSphereProduct x → dist (F x) (f i x) < δ n) ∧
      (∀ x, unitSphereProduct x → dist (G x) (g i x) < δ n) :=
    ((Metric.tendstoUniformlyOn_iff.mp cF _ (hpos n)).and
      (Metric.tendstoUniformlyOn_iff.mp cG _ (hpos n))).frequently.filter_mono
        (Ultrafilter.of_le atTop)
  obtain ⟨φ, hφ, happrox⟩ := extraction_forall_of_frequently often
  refine ⟨φ, F, G, hφ, inv, lF, lG, ?_, ?_⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hδ.eventually_lt_const hε] with n hn
    exact fun x hx ↦ ((happrox n).1 x hx).trans hn
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hδ.eventually_lt_const hε] with n hn
    exact fun x hx ↦ ((happrox n).2 x hx).trans hn

/-- Pointwise convergence with mutually inverse limits and the original control constant. -/
theorem ascoli {L : ℝ} (hL : 0 < L) (f g : ℕ → E → E)
    (hp : ∀ i, MapPair (f i) (g i)) (lf : ∀ i, Controlled L (f i))
    (lg : ∀ i, Controlled L (g i)) :
    ∃ (φ : ℕ → ℕ) (F G : E → E), StrictMono φ ∧ MapPair F G ∧
      Controlled L F ∧ Controlled L G ∧
      (∀ x, unitSphereProduct x → Tendsto (fun i ↦ f (φ i) x) atTop (𝓝 (F x))) ∧
      (∀ y, unitSphereProduct y → Tendsto (fun i ↦ g (φ i) y) atTop (𝓝 (G y))) := by
  obtain ⟨φ, F, G, hφ, hp', lf', lg', cf, cg⟩ := ascoli_uniformly hL f g hp lf lg
  exact ⟨φ, F, G, hφ, hp', lf', lg', fun _ hx ↦ cf.tendsto_at hx, fun _ hy ↦ cg.tendsto_at hy⟩

end Hopf.Ambient.Cheeger.Parametric.Comparison
