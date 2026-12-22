module

public import Submersion.Interval.Windows.Powers

/-!
# Arbitrarily short collars at all finite-order exceptional zeros

Each center has its own derivative budget. The final radius is chosen
after this budget, spending one power to recover uniform control.
A threefold enlarged neighborhood isolates the center.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Windows

open Assembly Factorization Metric
open scoped Classical

variable {d r n j M : ℕ} {H : Type} [NormedAddCommGroup H]
  {σ : ℝ → ℝ} {z x : ℝ}

section

variable [NormedSpace ℝ H] {X : ℝ → Rows H d}

def live (X : ℝ → Rows H d) := {x | x ∈ large ∧ ¬ FlatAt X x}

theorem live_open (s : ContDiffOn ℝ ∞ X inputDomain) : IsOpen (live X) :=
  isClosed_compl_iff.mp (gaps s).closed

structure Location (X : ℝ → Rows H d) (M : ℕ) (σ : ℝ → ℝ) : Prop where
  gauge : Gauge σ
  zero : ∀ x ∈ large, σ x = 0 ↔ ∀ i < M*2, iteratedDeriv i X x = 0

theorem Location.sub (h : Location X M σ) : active σ ⊆ live X := by
  intro x hx
  exact ⟨hx.1, fun f ↦ hx.2.ne' ((h.zero x hx.1).mpr fun i _ ↦ f i)⟩

theorem Location.high (h : Location X M σ) (hz : z ∈ live X \ active σ) :
    ∀ i < M*2, iteratedDeriv i X z = 0 := by
  apply (h.zero _ hz.1.1).mp
  exact le_antisymm (le_of_not_gt fun p ↦ hz.2 ⟨hz.1.1, p⟩) (h.gauge.nonneg _ hz.1.1)

theorem Location.center_zero (h : Location X M σ) (p : 0 < M)
    (hz : z ∈ live X \ active σ) : X z = 0 := by
  simpa using h.high hz 0 (by omega)

theorem Location.dist (h : Location X M σ) (hx : x ∈ large) (hz : z ∈ large)
    (zero : ∀ i < M*2, iteratedDeriv i X z = 0) : σ x ≤ dist x z := by
  have e := (h.zero _ hz).mpr zero
  rw [dist_comm]
  linarith only [e, h.gauge.lip _ hz _ hx, h.gauge.nonneg _ hx]

end

theorem short_radius {ε K : ℝ} (e : 0 < ε) (k : 0 ≤ K) :
    ∃ R ∈ Ioc (0:ℝ) 1, 3*R < ε ∧ K*R ≤ 1 := by
  let R := min 1 (min (ε/4) (1/(K+1)))
  have p : 0 < R := by unfold R; positivity
  have a : R ≤ ε/4 := (min_le_right _ _).trans (min_le_left _ _)
  have b : R ≤ 1/(K+1) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at b
  exact ⟨R, ⟨p, min_le_left _ _⟩, by linarith, by linarith⟩

variable [InnerProductSpace ℝ H] [CompleteSpace H] {X : ℝ → Rows H d}

theorem preliminary (ft : FiniteType d r n) (sm : ContDiffOn ℝ ∞ X inputDomain)
    (rank : ∀ t ∈ inputDomain, rowRank (X t) ≤ r)
    (h : Location X (j+3) σ) (hz : z ∈ live X \ active σ) :
    ∃ G : ℝ → Pair H d n, ∃ K : ℝ, 0 ≤ K ∧
    ∀ᶠ t in 𝓝 z, t ∈ live X ∧ (t ≠ z → X t ≠ 0) ∧ Good X G t ∧
      ∀ R ∈ Ioc (0:ℝ) 1, dist t z < R → Control j (j+3) K R G t := by
  obtain ⟨i, hi⟩ := not_forall.mp hz.1.2
  have ex : ∃ k, iteratedDeriv k X z ≠ 0 := ⟨i, hi⟩
  let k := Nat.find ex
  have nz : iteratedDeriv k X z ≠ 0 := Nat.find_spec ex
  have zero : ∀ i < k, iteratedDeriv i X z = 0 :=
    fun i hi ↦ not_not.mp (Nat.find_min ex hi)
  have ge : (j+3)*2 ≤ k := le_of_not_gt fun l ↦ nz (h.high hz k l)
  obtain ⟨Y, sy, ry, y, eq⟩ := deflate sm rank hz.1.1 zero nz
  obtain ⟨F, good⟩ := nonzero_chart ft sy ry hz.1.1 y
  let G := excess z k (j+3) F
  have g : ContDiffAt ℝ ∞ G z := excess_smooth good.self_of_nhds.smooth _ _ _
  obtain ⟨A, a, bound⟩ := local_jets j g
  have center := core_sub (large_sub hz.1.1)
  have ne := (sy.contDiffAt (isOpen_Ioo.mem_nhds center)).continuousAt.eventually
    (eventually_ne_nhds y)
  refine ⟨fun t ↦ (t-z)^(j+3) • G t, 2^j * (↑(j+3:ℕ)+1:ℝ)^(j+3) * A, by positivity, ?_⟩
  filter_upwards [(live_open sm).eventually_mem hz.1, good, bound, ne] with t mem ht b yt
  have val := eq t (core_sub (large_sub mem.1))
  refine ⟨mem, fun e ↦ ?_, power_good ht (by omega : 0 < j+3) ge val, ?_⟩
  · rw [val]
    exact smul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr e)) yt
  · intro R hr near
    exact power_control (excess_smooth ht.smooth z k (j+3)) (by omega) a b hr.1 hr.2 near

theorem collar (ft : FiniteType d r n) (sm : ContDiffOn ℝ ∞ X inputDomain)
    (rank : ∀ t ∈ inputDomain, rowRank (X t) ≤ r)
    (h : Location X (j+3) σ) (hz : z ∈ live X \ active σ) :
    ∃ R ∈ Ioc (0:ℝ) 1, ∃ G : ℝ → Pair H d n,
      (∀ t, dist t z < 3*R → t ∈ live X ∧ (t ≠ z → X t ≠ 0)) ∧
      ∀ t, dist t z < R → Good X G t ∧ Control j (j+2) 1 R G t := by
  obtain ⟨G, K, k, q⟩ := preliminary ft sm rank h hz
  obtain ⟨ε, pos, b⟩ := Metric.eventually_nhds_iff.mp q
  obtain ⟨R, pr, e, small⟩ := short_radius pos k
  refine ⟨R, pr, G, fun t ht ↦ ⟨(b (ht.trans e)).1, (b (ht.trans e)).2.1⟩, ?_⟩
  intro t ht
  have localData := b (show dist t z < ε by linarith [pr.1])
  refine ⟨localData.2.2.1, ?_⟩
  intro i hi
  refine (localData.2.2.2 R pr ht i hi).trans ?_
  rw [show j+3-i = (j+2-i)+1 by omega, pow_succ', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right small (pow_nonneg pr.1.le _)

end Submersion.Interval.Windows
