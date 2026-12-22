module

public import Submersion.Interval.Windows.Exceptional

/-!
# The third bank and the uniform estimates near the full flat set

At each active collar the previous estimate costs at most one power
of its radius per derivative. Two spare powers suffice for extension
by zero, including at any accumulation of the centers.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Windows

open Assembly Factorization

variable {d r n j M : ℕ} {K W x R : ℝ} {σ : ℝ → ℝ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V}
  {H : Type} [NormedAddCommGroup H]

section

variable [NormedSpace ℝ H] {X : ℝ → Rows H d}

def Decay (X : ℝ → Rows H d) (j : ℕ) (K : ℝ) (f : ℝ → V) (x : ℝ) : Prop :=
  ∀ i ≤ j, ‖iteratedDeriv i f x‖ ≤ K ∧
    ∀ z ∈ large, FlatAt X z → ‖iteratedDeriv i f x‖ ≤ K * dist x z ^ 2

theorem Control.decay (c : Control j M K R f x) (p : 0 ≤ K) (ge : j+2 ≤ M)
    (r : R ∈ Icc (0:ℝ) 1) (near : ∀ z ∈ large, FlatAt X z → R ≤ dist x z) :
    Decay X j K f x := by
  intro i hi
  have s := c i hi
  refine ⟨s.trans (mul_le_of_le_one_right p (pow_le_one₀ r.1 r.2)), ?_⟩
  intro z hz flat
  have e := pow_le_pow_of_le_one r.1 r.2 (show 2 ≤ M-i by omega)
  exact s.trans (mul_le_mul_of_nonneg_left
    (e.trans (pow_le_pow_left₀ r.1 (near z hz flat) 2)) p)

theorem Control.shorten (c : Control j (j+3) K R f x) (p : 0 ≤ K)
    {S : ℝ} (l : 0 ≤ R) (le : R ≤ S) (s : S ≤ 1) :
    Control j (j+2) K S f x := by
  intro i hi
  refine (c i hi).trans (mul_le_mul_of_nonneg_left ?_ p)
  exact (pow_le_pow_left₀ l le _).trans
    (pow_le_pow_of_le_one (l.trans le) s (by omega))

theorem exception_disjoint (h : Location X (j+3) σ) {ρ : ℝ → ℝ}
    (radii : ∀ z ∈ live X \ active σ, ρ z ∈ Ioc (0:ℝ) 1)
    (iso : ∀ z ∈ live X \ active σ, ∀ t, dist t z < 3*ρ z →
      t ∈ live X ∧ (t ≠ z → X t ≠ 0)) :
    Collars (live X) (live X \ active σ) ρ := by
  have l {t z} (ht : t ∈ live X \ active σ) (hz : z ∈ live X \ active σ) (ne : t ≠ z) :
      3*ρ z ≤ dist t z := le_of_not_gt fun e ↦
    (iso _ hz _ e).2 ne (h.center_zero (by omega) ht)
  refine ⟨sdiff_subset, by rw [sdiff_sdiff_cancel_left h.sub]; exact h.gauge.op,
    fun _ hz ↦ (radii _ hz).1, ?_⟩
  intro x hx y hy ne
  unfold Apart
  linarith only [l hx hy ne, l hy hx ne.symm, dist_comm x y, (radii x hx).1, (radii y hy).1]

end

def fillCost (j : ℕ) (W K : ℝ) := cost j W (max K 1)

theorem fill_ge (p : Profiles j W) (K : ℝ) : max K 1 ≤ fillCost j W K :=
  p.ge (zero_le_one.trans (le_max_right _ _))

variable [InnerProductSpace ℝ H] [CompleteSpace H] {X : ℝ → Rows H d}

theorem fill (ft : FiniteType d r n) (sm : ContDiffOn ℝ ∞ X inputDomain)
    (rank : ∀ t ∈ inputDomain, rowRank (X t) ≤ r) (h : Location X (j+3) σ)
    (p : Profiles j W) (k : 0 ≤ K)
    {F : ℝ → Pair H d (n+n)}
    (old : ∀ t ∈ active σ, Good X F t ∧ Control j (j+3) K (σ t) F t) :
    ∃ G : ℝ → Pair H d (n+n+n), ∀ t ∈ live X,
      Good X G t ∧ Decay X j (fillCost j W K) G t := by
  let T := live X \ active σ
  have data (z) (hz : z ∈ T) := collar ft sm rank h hz
  choose! ρ radii G iso fresh using data
  have c := exception_disjoint h radii iso
  have kl : K ≤ max K 1 := le_max_left _ _
  have costK := kl.trans (fill_ge p K)
  have l : 0 ≤ fillCost j W K := k.trans costK
  have good {x} (hx : x ∈ live X) (ne : x ∉ T) : x ∈ active σ :=
    Classical.byContradiction fun e ↦ ne ⟨hx, e⟩
  refine ⟨paste T ρ F G, ?_⟩
  intro x hx
  by_cases on : ∃ z ∈ T, dist x z < ρ z
  · obtain ⟨z, hz, near⟩ := on
    obtain ⟨a, b⟩ := fresh z hz x near
    have pri (ne : x ≠ z) : Good X F x ∧ Control j (j+2) (max K 1) (ρ z) F x := by
      obtain ⟨u, v⟩ := old x (good hx (c.off_center hz near ne))
      have small := (h.dist hx.1 hz.1.1 (h.high hz)).trans near.le
      have e := v.shorten k (h.gauge.nonneg x hx.1) small (radii z hz).2
      exact ⟨u, e.weaken (radii z hz).1.le kl⟩
    obtain ⟨u, v⟩ := c.local_data p (by omega : j ≤ j+2) (k.trans kl) hz near
      (G := G) ⟨a, b.weaken (radii z hz).1.le (le_max_right _ _)⟩ pri
    refine ⟨u, v.decay l le_rfl ⟨(radii z hz).1.le, (radii z hz).2⟩ ?_⟩
    intro y _ hy
    have far : 3*ρ z ≤ dist y z :=
      le_of_not_gt fun e ↦ (iso z hz y e).1.2 hy
    linarith only [far, near, dist_triangle_left y z x, (radii z hz).1]
  · have mem := good hx (c.off hx on).2
    obtain ⟨u, v⟩ := c.outside_data G k hx on mem.2.le (old x mem)
    exact ⟨u, (v.weaken mem.2.le costK).decay l (by omega)
      ⟨mem.2.le, h.gauge.small _ hx.1⟩
      (fun z hz flat ↦ h.dist hx.1 hz (fun i _ ↦ flat i))⟩

end Submersion.Interval.Windows
