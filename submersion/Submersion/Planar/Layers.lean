module

public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith

/-!
# Nested sets for the planar projection

A variant of the derived sets in the planar paper, §2. We realize *all* finite depths
simultaneously. In a binary array, row zero is reserved for markers. At a point of stratum
`q`, the first nonempty data row is `q+1`. Turning on a remote bit in a lower row approximates
the point by lower strata. Turning on a remote marker gives a point in the open test set.
-/

open Set Filter Topology

@[expose] public section

noncomputable section

namespace Submersion.Planar

/-- Test sets, coefficient supports and strata in the transverse coordinate. -/
structure Layers where
  test : ℕ → Set ℝ
  good : ℕ → Set ℝ
  stratum : ℕ → Set ℝ
  test_open : ∀ k, IsOpen (test k)
  good_open : ∀ k, IsOpen (good k)
  unique : ∀ {k j z}, z ∈ test k → z ∈ test j → k = j
  avoid : ∀ {k j z}, k < j → z ∈ good k → z ∉ test j
  positive : ∀ k, stratum k ⊆ good k
  contact : ∀ k, stratum k ⊆ closure (test k)
  step : ∀ k, stratum (k + 1) ⊆ closure (stratum k)
  origin : ∀ k, (0 : ℝ) ∈ closure (stratum k)

namespace Binary

abbrev Code := ℕ → ℕ → Bool

def blank : Code := fun _ _ ↦ false

def clear (q : ℕ) (a : Code) : Prop :=
  (∀ i, a 0 i = false) ∧ ∀ p < q, ∀ i, a (p + 1) i = false

def layer (q : ℕ) : Set Code :=
  {a | clear q a ∧ ∃ n, a (q + 1) n = true}

/-- The first marker determines the order and excludes earlier data in lower rows. -/
def marked (q : ℕ) : Set Code :=
  {a | ∃ n : ℕ, n.unpair.1 = q ∧ a 0 n = true ∧ (∀ i < n, a 0 i = false) ∧
    ∀ p < q, ∀ i ≤ n, a (p + 1) i = false}

def visible (q : ℕ) : Set Code :=
  {a | ∃ n, a (q + 1) n = true ∧ ∀ i ≤ n, a 0 i = false}

theorem unique {q r : ℕ} {a : Code} (h : a ∈ marked q) (k : a ∈ marked r) : q = r := by
  obtain ⟨n, hn, tn, before, _⟩ := h
  obtain ⟨m, hm, tm, earlier, _⟩ := k
  rcases lt_trichotomy n m with l | e | l
  · exact Bool.noConfusion (tn.symm.trans (earlier n l))
  · exact hn.symm.trans (e ▸ hm)
  · exact Bool.noConfusion (tm.symm.trans (before m l))

theorem avoid {q r : ℕ} {a : Code} (lt : q < r)
    (h : a ∈ visible q) (k : a ∈ marked r) : False := by
  obtain ⟨n, tn, before⟩ := h
  obtain ⟨m, _, tm, _, early⟩ := k
  rcases le_total n m with l | l
  · exact Bool.noConfusion (tn.symm.trans (early q lt n l))
  · exact Bool.noConfusion (tm.symm.trans (before m l))

private theorem bit (a : Code) (i j : ℕ) : ∀ᶠ b in 𝓝 a, b i j = a i j :=
  (show Continuous (fun b : Code ↦ b i j) by fun_prop).continuousAt.eventually
    (show ∀ᶠ v in 𝓝 (a i j), v = a i j by simp [nhds_discrete])

theorem marked_open (q : ℕ) : IsOpen (marked q) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro a ⟨n, hn, tn, before, early⟩
  have h₀ : ∀ᶠ b in 𝓝 a, ∀ i ∈ Finset.range n, b 0 i = a 0 i :=
    (eventually_all_finset _).mpr fun i _ ↦ bit a 0 i
  have h₁ : ∀ᶠ b in 𝓝 a, ∀ p ∈ Finset.range q, ∀ i ∈ Finset.range (n + 1),
      b (p + 1) i = a (p + 1) i :=
    (eventually_all_finset _).mpr fun p _ ↦ (eventually_all_finset _).mpr fun i _ ↦ bit a _ _
  filter_upwards [bit a 0 n, h₀, h₁] with b h e f
  exact ⟨n, hn, h.trans tn, fun i hi ↦ (e i (Finset.mem_range.mpr hi)).trans (before i hi),
    fun p hp i hi ↦ (f p (Finset.mem_range.mpr hp) i
      (Finset.mem_range_succ_iff.mpr hi)).trans (early p hp i hi)⟩

theorem visible_open (q : ℕ) : IsOpen (visible q) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro a ⟨n, h, before⟩
  have h₀ : ∀ᶠ b in 𝓝 a, ∀ i ∈ Finset.range (n + 1), b 0 i = a 0 i :=
    (eventually_all_finset _).mpr fun i _ ↦ bit a _ _
  filter_upwards [bit a (q + 1) n, h₀] with b e f
  exact ⟨n, e.trans h, fun i hi ↦
    (f i (Finset.mem_range_succ_iff.mpr hi)).trans (before i hi)⟩

def mark (a : Code) (r n : ℕ) : Code :=
  fun i j ↦ if i = r ∧ j = n then true else a i j

theorem tendsto_mark (a : Code) (r : ℕ) : Tendsto (mark a r) atTop (𝓝 a) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop j] with n hn
  simp [mark, hn.ne]

theorem mark_layer {a : Code} {q : ℕ} (h : clear q a) (n : ℕ) :
    mark a (q + 1) n ∈ layer q := by
  refine ⟨⟨fun i ↦ by simp [mark, h.1], fun p hp i ↦ ?_⟩, n, by simp [mark]⟩
  simp [mark, hp.ne, h.2 p hp]

theorem mark_test {a : Code} {q : ℕ} (h : clear q a) (n : ℕ) :
    mark a 0 (Nat.pair q n) ∈ marked q := by
  refine ⟨Nat.pair q n, by simp, by simp [mark], fun i hi ↦ ?_, fun p hp i _ ↦ ?_⟩
  · simp [mark, hi.ne, h.1]
  · simp [mark, h.2 p hp]

/-- Translate the embedded blank array to the origin. A nearest point selection need
only be continuous at points of the compact image. -/
theorem realization :
    ∃ (e : Code → ℝ) (p : ℝ → Code), Continuous e ∧ e blank = 0 ∧
      ∀ a, p (e a) = a ∧ ContinuousAt p (e a) := by
  let u := cantorSetHomeomorphNatToBool.trans cantorSpaceHomeomorphNatToCantorSpace
  let e : Code → ℝ := fun a ↦ (u.symm a : ℝ) - (u.symm blank : ℝ)
  have he : Continuous e := (continuous_subtypeVal.comp u.symm.continuous).sub continuous_const
  have hinj : Function.Injective e := fun _ _ h ↦
    u.symm.injective (Subtype.ext (sub_left_inj.mp h))
  have hem := (he.isClosedEmbedding hinj).isEmbedding
  have nearest (x : ℝ) : ∃ b, ∀ a, dist x (e b) ≤ dist x (e a) := by
    obtain ⟨y, ⟨b, rfl⟩, hy⟩ := (isCompact_range he).exists_infDist_eq_dist
      (Set.range_nonempty e) x
    exact ⟨b, fun a ↦ hy ▸ Metric.infDist_le_dist_of_mem (Set.mem_range_self a)⟩
  choose p hp using nearest
  have left (a : Code) : p (e a) = a := by
    apply hinj
    exact (dist_le_zero.mp (show dist (e a) (e (p (e a))) ≤ 0 by
      simpa using hp (e a) a)).symm
  refine ⟨e, p, he, sub_self _, fun a ↦ ⟨left a, ?_⟩⟩
  rw [ContinuousAt, left, hem.tendsto_nhds_iff, tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun x ↦ dist x (e a) + dist x (e a)) (𝓝 (e a)) (𝓝 0) := by
    have cont : Continuous (fun x ↦ dist x (e a) + dist x (e a)) := by fun_prop
    simpa using cont.tendsto (e a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ dist_nonneg) fun x ↦ ?_
  refine (dist_triangle _ x _).trans (add_le_add ?_ le_rfl)
  rw [dist_comm]
  exact hp x a

end Binary

open Binary in
theorem layers_exist : Nonempty Layers := by
  obtain ⟨e, p, he, hb, hp⟩ := realization
  let lift (s : Set Code) := interior (p ⁻¹' s)
  have inside {s : Set Code} {z : ℝ} (h : z ∈ lift s) : p z ∈ s :=
    show z ∈ p ⁻¹' s from interior_subset h
  have mem {s : Set Code} (hs : IsOpen s) {a} (ha : a ∈ s) : e a ∈ lift s := by
    apply mem_interior_iff_mem_nhds.mpr
    exact (hp a).2.preimage_mem_nhds (hs.mem_nhds (by rwa [(hp a).1]))
  have density (q : ℕ) (a : Code) (ha : clear q a) : e a ∈ closure (e '' layer q) :=
    mem_closure_of_tendsto ((he.tendsto a).comp (tendsto_mark a (q + 1)))
      (Eventually.of_forall fun n ↦ mem_image_of_mem _ (mark_layer ha n))
  refine ⟨⟨fun q ↦ lift (marked q), fun q ↦ lift (visible q), fun q ↦ e '' layer q,
    fun _ ↦ isOpen_interior, fun _ ↦ isOpen_interior,
    fun {_ _ _} h k ↦ unique (inside h) (inside k),
    fun {_ _ _} lt h k ↦ avoid lt (inside h) (inside k),
    ?_, ?_, ?_, ?_⟩⟩
  · rintro q _ ⟨a, ⟨h, n, hn⟩, rfl⟩
    exact mem (visible_open q) ⟨n, hn, fun i _ ↦ h.1 i⟩
  · rintro q _ ⟨a, ⟨h, _⟩, rfl⟩
    have ht : Tendsto (Nat.pair q) atTop atTop := tendsto_atTop_mono (Nat.right_le_pair q)
      tendsto_id
    exact mem_closure_of_tendsto ((he.tendsto a).comp ((tendsto_mark a 0).comp ht))
      (Eventually.of_forall fun n ↦ mem (marked_open q) (mark_test h n))
  · rintro q _ ⟨a, ⟨h, _⟩, rfl⟩
    exact density q a ⟨h.1, fun p l ↦ h.2 p (by omega)⟩
  · intro q
    rw [← hb]
    exact density q blank ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

end Submersion.Planar
