module

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.Algebra.Group.Neighborhood
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas

/-!
# The open mapping theorem for complete metrizable spaces

A continuous linear surjection between complete first countable topological vector spaces is open if
the target is Hausdorff. Hence small elements of the target have small preimages, measured by
continuous seminorms. This is Lemma 6.13 of the paper.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Resolution

/-- For a continuous linear surjection onto a Baire space, the closure of the image of a
neighborhood of zero is a neighborhood of zero. -/
theorem closure_image_mem_nhds {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [BaireSpace Y]
    (T : X →L[ℝ] Y) (surj : Function.Surjective T) {U : Set X} (hU : U ∈ 𝓝 0) :
    closure (T '' U) ∈ 𝓝 (0 : Y) := by
  obtain ⟨W, hW, sub⟩ := exists_nhds_half_neg hU
  -- the dilates of the closure of the image of `W` cover the target
  let F (n : ℕ) : Set Y := (fun y ↦ ((n : ℝ) + 1)⁻¹ • y) ⁻¹' closure (T '' W)
  have closed (n) : IsClosed (F n) := isClosed_closure.preimage (continuous_const_smul _)
  have cover : ⋃ n, F n = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨x, rfl⟩ := surj y
    have tends : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • x) atTop (𝓝 0) := by
      simpa only [one_div, zero_smul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
    obtain ⟨n, hn⟩ := (tends.eventually_mem hW).exists
    exact Set.mem_iUnion.mpr ⟨n, subset_closure ⟨_, hn, map_smul T _ x⟩⟩
  obtain ⟨n, y₀, hy₀⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  have ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have shift : Tendsto (fun v : Y ↦ y₀ + ((n : ℝ) + 1) • v) (𝓝 0) (𝓝 y₀) := by
    have cont : Continuous fun v : Y ↦ y₀ + ((n : ℝ) + 1) • v :=
      continuous_const.add (continuous_const_smul _)
    simpa using cont.tendsto 0
  filter_upwards [shift.eventually_mem (isOpen_interior.mem_nhds hy₀)] with v hv
  have h₁ : ((n : ℝ) + 1)⁻¹ • (y₀ + ((n : ℝ) + 1) • v) ∈ closure (T '' W) :=
    interior_subset (s := F n) hv
  have h₂ : ((n : ℝ) + 1)⁻¹ • y₀ ∈ closure (T '' W) := interior_subset (s := F n) hy₀
  have mem := map_mem_closure₂ (u := T '' U) continuous_sub h₁ h₂ (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨x - x', sub x hx x' hx', map_sub T x x'⟩)
  rwa [smul_add, inv_smul_smul₀ ne, add_sub_cancel_left] at mem

/-- Let `f` be a continuous homomorphism from a complete first countable group to a Hausdorff group
such that the closures of the images of neighborhoods of zero are neighborhoods of zero. Then the
images themselves are neighborhoods of zero. -/
theorem image_mem_nhds_of_closure {X Y : Type*} [AddCommGroup X] [UniformSpace X]
    [IsUniformAddGroup X] [FirstCountableTopology X] [CompleteSpace X] [AddCommGroup Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [T2Space Y] (f : X →+ Y) (hf : Continuous f)
    (near : ∀ U ∈ 𝓝 (0 : X), closure (f '' U) ∈ 𝓝 (0 : Y)) {U : Set X} (hU : U ∈ 𝓝 0) :
    f '' U ∈ 𝓝 (0 : Y) := by
  -- neighborhoods `v k` of zero with `v (k + 1) + v (k + 1) ⊆ v k` and `v 0 ⊆ K`, `K` closed
  obtain ⟨u, hu, add⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero X
  obtain ⟨K, hK, closed, KU⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨m, hm⟩ := hu.mem_iff.mp hK
  let v (k : ℕ) : Set X := u (m + k)
  have mem (k) : v k ∈ 𝓝 (0 : X) := hu.mem _
  have anti {j k : ℕ} (h : j ≤ k) : v k ⊆ v j := hu.antitone (by omega)
  have small {W : Set X} (hW : W ∈ 𝓝 0) : ∃ k, v k ⊆ W := by
    obtain ⟨k, hk⟩ := hu.mem_iff.mp hW
    exact ⟨k, (hu.antitone (Nat.le_add_left k m)).trans hk⟩
  have half (k) {a b : X} (ha : a ∈ v (k + 1)) (hb : b ∈ v (k + 1)) : a + b ∈ v k :=
    add _ (Set.add_mem_add ha hb)
  refine mem_of_superset (near _ (mem 1)) fun y hy ↦ ?_
  -- successive approximation: `z k` is the residual after `k` steps
  have step (k : ℕ) (z : Y) : ∃ a : X, z ∈ closure (f '' v (k + 1)) →
      a ∈ v (k + 1) ∧ z - f a ∈ closure (f '' v (k + 2)) := by
    by_cases hz : z ∈ closure (f '' v (k + 1))
    · have nbhd : (fun z' ↦ z - z') ⁻¹' closure (f '' v (k + 2)) ∈ 𝓝 z :=
        (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
          (by simpa using near _ (mem (k + 2)))
      obtain ⟨_, h, a, ha, rfl⟩ := mem_closure_iff_nhds.mp hz _ nbhd
      exact ⟨a, fun _ ↦ ⟨ha, h⟩⟩
    · exact ⟨0, fun h ↦ absurd h hz⟩
  choose a ha using step
  let z (k : ℕ) : Y := Nat.rec y (fun k z ↦ z - f (a k z)) k
  have hz (k) : z k ∈ closure (f '' v (k + 1)) := by
    induction k with
    | zero => exact hy
    | succ k ih => exact (ha k (z k) ih).2
  let x (k : ℕ) : X := a k (z k)
  have hx (k) : x k ∈ v (k + 1) := (ha k (z k) (hz k)).1
  let S (k : ℕ) : X := ∑ i ∈ Finset.range k, x i
  have sums (k) : f (S k) = y - z k := by
    induction k with
    | zero =>
      change f (∑ i ∈ Finset.range 0, x i) = y - y
      rw [Finset.sum_range_zero, map_zero, sub_self]
    | succ k ih =>
      change f (∑ i ∈ Finset.range (k + 1), x i) = y - (z k - f (x k))
      rw [Finset.sum_range_succ, map_add, show f (∑ i ∈ Finset.range k, x i) = y - z k from ih]
      abel
  have tail (j : ℕ) : ∀ k, ∑ i ∈ Finset.range j, x (k + i) ∈ v k := by
    induction j with
    | zero => exact fun k ↦ by simpa using mem_of_mem_nhds (mem k)
    | succ j ih =>
      intro k
      rw [Finset.sum_range_succ', add_zero]
      refine half k ?_ (hx k)
      simpa only [add_assoc, add_comm 1] using ih (k + 1)
  have diff {k n : ℕ} (h : k ≤ n) : S n - S k ∈ v k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    simpa only [S, Finset.sum_range_add, add_sub_cancel_left] using tail j k
  have cauchy : CauchySeq S := by
    refine cauchySeq_iff.mpr fun W hW ↦ ?_
    rw [uniformity_eq_comap_nhds_zero_swapped, Filter.mem_comap] at hW
    obtain ⟨O, hO, sub⟩ := hW
    obtain ⟨O', hO', sub'⟩ := exists_nhds_half_neg hO
    obtain ⟨k, hk⟩ := small hO'
    refine ⟨k, fun n hn n' hn' ↦ sub ?_⟩
    have mem := sub' _ (hk (diff hn)) _ (hk (diff hn'))
    rwa [sub_sub_sub_cancel_right] at mem
  obtain ⟨x₀, lim⟩ := cauchySeq_tendsto_of_complete cauchy
  have inK : x₀ ∈ K := closed.mem_of_tendsto lim (.of_forall fun k ↦ hm <| by
    have first := tail k 0
    simp only [zero_add] at first
    exact first)
  have res : Tendsto z atTop (𝓝 0) := by
    refine (closed_nhds_basis (0 : Y)).tendsto_right_iff.mpr fun O hO ↦ ?_
    obtain ⟨k, hk⟩ := small (hf.continuousAt.preimage_mem_nhds (by simpa using hO.1))
    filter_upwards [eventually_ge_atTop k] with n hn
    exact closure_minimal (Set.image_subset_iff.mpr ((anti (by omega)).trans hk)) hO.2 (hz n)
  have lim₁ : Tendsto (fun k ↦ f (S k)) atTop (𝓝 (f x₀)) := (hf.tendsto x₀).comp lim
  have lim₂ : Tendsto (fun k ↦ f (S k)) atTop (𝓝 y) := by
    simpa only [sums, sub_zero] using (tendsto_const_nhds (x := y)).sub res
  exact ⟨x₀, KU inK, tendsto_nhds_unique lim₁ lim₂⟩

/-- **Open mapping theorem.** A continuous linear surjection from a complete first countable
topological vector space onto a Hausdorff Baire space is open. -/
theorem isOpenMap_of_surjective {X Y : Type*} [AddCommGroup X] [Module ℝ X] [UniformSpace X]
    [IsUniformAddGroup X] [ContinuousSMul ℝ X] [FirstCountableTopology X] [CompleteSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [BaireSpace Y] [T2Space Y] (T : X →L[ℝ] Y)
    (surj : Function.Surjective T) : IsOpenMap T := by
  refine IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mpr fun s hs ↦ ?_
  exact mem_of_superset (image_mem_nhds_of_closure T.toLinearMap.toAddMonoidHom T.continuous
    (fun U hU ↦ closure_image_mem_nhds T surj hU) hs) (Set.image_preimage_subset _ _)

/-- **Lifting neighborhoods.** Let `T` be a continuous linear surjection between complete first
countable topological vector spaces with Hausdorff target, for example between Fréchet spaces. For
every continuous seminorm `p` on the source there are a continuous seminorm `q` on the target and
`ε > 0` such that every `y` with `q y < ε * a`, where `a > 0`, is the image of some `x` with
`p x < a`. -/
theorem exists_seminorm_lift {X Y : Type*} [AddCommGroup X] [Module ℝ X] [UniformSpace X]
    [IsUniformAddGroup X] [ContinuousSMul ℝ X] [FirstCountableTopology X] [CompleteSpace X]
    [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y] [IsUniformAddGroup Y] [ContinuousSMul ℝ Y]
    [FirstCountableTopology Y] [CompleteSpace Y] [T2Space Y] (T : X →L[ℝ] Y)
    (surj : Function.Surjective T) (p : Seminorm ℝ X) (hp : Continuous p) :
    ∃ (q : Seminorm ℝ Y) (ε : ℝ), Continuous q ∧ 0 < ε ∧
      ∀ a : ℝ, 0 < a → ∀ y : Y, q y < ε * a → ∃ x : X, T x = y ∧ p x < a := by
  have : (uniformity Y).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  -- the gauge of the image of the unit ball of `p`
  let B : Set Y := T '' p.ball 0 1
  have hB : B ∈ 𝓝 (0 : Y) := by
    simpa using (isOpenMap_of_surjective T surj).image_mem_nhds (Seminorm.ball_mem_nhds hp one_pos)
  have convex : Convex ℝ B := (p.convex_ball 0 1).linear_image T.toLinearMap
  have balanced : Balanced ℝ B := (p.balanced_ball_zero 1).image T.toLinearMap
  have absorbent : Absorbent ℝ B := absorbent_nhds_zero hB
  refine ⟨gaugeSeminorm balanced convex absorbent, 1, continuous_gauge convex hB, one_pos,
    fun a ha y hy ↦ ?_⟩
  rw [one_mul] at hy
  have lt : gauge B (a⁻¹ • y) < 1 := by
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr ha.le), smul_eq_mul, inv_mul_lt_iff₀ ha, mul_one]
    exact hy
  obtain ⟨x, hx, eq⟩ :=
    setOfPred_gauge_lt_one_subset_self convex (mem_of_mem_nhds hB) absorbent lt
  refine ⟨a • x, by rw [map_smul, eq, smul_inv_smul₀ ha.ne'], ?_⟩
  rw [map_smul_eq_mul, Real.norm_of_nonneg ha.le]
  exact mul_lt_of_lt_one_right ha (p.mem_ball_zero.mp hx)

end Resolution
