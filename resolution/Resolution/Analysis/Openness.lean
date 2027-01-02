module

public import Resolution.Analysis.Dilation
public import Resolution.Analysis.Hadamard
public import Submersion.Interval.Compact

/-!
# Exactness on smooth germs is an open condition

If two matrices of functions on a finite-dimensional space are exact on the smooth germs at a point,
then they are exact on the smooth germs at all points near it (`ExactNear.eventually`). Otherwise
there is a sequence that converges to the given point and, near each of its points, a smooth
solution of the first system that does not lie in the image of the second matrix. The products of
these solutions with cutoff functions of disjoint supports and with small positive numbers have a
smooth sum. The sum is a solution of the first system near the given point, and it does not lie in
the image of the second matrix.

So a graded complex that is exact over the smooth germs at a point of the zero section is exact over
the smooth germs at all points of the fibre of the tube through this point
(`GradedComplex.smoothExact_of_zero`). It is exact near the point of the zero section, and the
dilations of the normal variables give the other points of the fibre. It is also exact over the
smooth germs at all points of the tube over a neighborhood of this point
(`GradedComplex.exists_smoothExact_of_zero`).
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

/-- If the points with a property accumulate at a point `p` that does not have the property, then
there is a sequence of them that converges to `p` such that the distance to `p` decreases at least
by the factor three in each step. -/
private theorem exists_seq_dist_lt {X : Type*} [MetricSpace X] {P : X → Prop} {p : X}
    (h : ∃ᶠ q in 𝓝 p, P q) (hp : ¬P p) :
    ∃ q : ℕ → X, (∀ n, P (q n)) ∧ (∀ n, 0 < dist (q n) p) ∧
      (∀ m n, m < n → dist (q n) p < dist (q m) p / 3) ∧ Tendsto q atTop (𝓝 p) := by
  have pos {q : X} (hq : P q) : 0 < dist q p := dist_pos.mpr fun h ↦ hp (h ▸ hq)
  obtain ⟨q, hq, lt⟩ := exists_seq_of_forall_finset_exists P
    (fun x y ↦ dist y p < dist x p / 3) fun s hs ↦ by
      have all : ∀ᶠ y in 𝓝 p, ∀ x ∈ s, dist y p < dist x p / 3 :=
        (Finset.eventually_all s).mpr fun x hx ↦
          Metric.ball_mem_nhds p (div_pos (pos (hs x hx)) (by norm_num))
      exact (h.and_eventually all).exists
  refine ⟨q, hq, fun n ↦ pos (hq n), lt, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have le (n : ℕ) : dist (q n) p ≤ dist (q 0) p * (1 / 3) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine (lt n (n + 1) n.lt_succ_self).le.trans ?_
      rw [pow_succ, ← mul_assoc, mul_one_div]
      exact div_le_div_of_nonneg_right ih (by norm_num)
  have tends := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num)
    (by norm_num)).const_mul (dist (q 0) p)
  rw [mul_zero] at tends
  exact squeeze_zero (fun n ↦ dist_nonneg) le tends

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {a b e : ℕ}

/-- A smooth solution of a linear system near a point can be changed away from the point to a smooth
solution on the whole space whose support is compact and lies in a given ball. -/
private theorem exists_compact_solution [FiniteDimensional ℝ X] {M : X → Matrix (Fin a) (Fin b) ℝ}
    {z : X → Fin b → ℝ} {q : X} (smooth : SmoothNear z q) (cycle : ∀ᶠ x in 𝓝 q, M x *ᵥ z x = 0)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ u : X → Fin b → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ (∀ x, M x *ᵥ u x = 0) ∧
      (∀ x, ε ≤ dist x q → u x = 0) ∧ ∀ᶠ x in 𝓝 q, u x = z x := by
  obtain ⟨U, op, hU, sz⟩ := smooth.exists_isOpen
  obtain ⟨O, sub, opO, hO⟩ := mem_nhds_iff.mp cycle
  obtain ⟨χ, sχ, one, supp⟩ := exists_cutoff (inter_mem
    (inter_mem (op.mem_nhds hU) (opO.mem_nhds hO)) (Metric.ball_mem_nhds q pos))
  have off (x : X) (hx : x ∉ tsupport χ) : χ x • z x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have cpt : IsCompact (tsupport χ) := Metric.isCompact_of_isClosed_isBounded
    (isClosed_tsupport χ) (Metric.isBounded_ball.subset fun x hx ↦ (supp hx).2)
  refine ⟨fun x ↦ χ x • z x, contDiff_cutoff_smul op sχ (fun x hx ↦ (supp hx).1.1) sz,
    .intro cpt off, fun x ↦ ?_, fun x hx ↦ off x fun h ↦ not_lt.mpr hx (supp h).2, ?_⟩
  · change M x *ᵥ (χ x • z x) = 0
    by_cases hx : x ∈ tsupport χ
    · have zero : M x *ᵥ z x = 0 := sub (supp hx).1.2
      rw [Matrix.mulVec_smul, zero, smul_zero]
    · rw [off x hx, Matrix.mulVec_zero]
  · filter_upwards [one] with x hx
    rw [hx, one_smul]

/-- **Exactness on smooth germs is an open condition.** If two matrices of functions on a
finite-dimensional space are exact on the smooth germs at a point, then they are exact on the smooth
germs at all points of a neighborhood. -/
theorem ExactNear.eventually [FiniteDimensional ℝ X] {M : X → Matrix (Fin a) (Fin b) ℝ}
    {N : X → Matrix (Fin b) (Fin e) ℝ} {p : X} (h : ExactNear M N p) :
    ∀ᶠ q in 𝓝 p, ExactNear M N q := by
  by_contra hn
  obtain ⟨q, hq, pos, lt, tends⟩ := exists_seq_dist_lt (not_eventually.mp hn) (not_not.mpr h)
  simp only [ExactNear, not_forall, not_exists, not_and, exists_prop] at hq
  choose z smooth cycle ne using hq
  choose u su cu zero far near using fun n ↦
    exists_compact_solution (smooth n) (cycle n) (div_pos (pos n) three_pos)
  obtain ⟨r, hr, sum, st⟩ := Submersion.Interval.compact_series su cu
  -- the sum of the series is a solution of the first system
  obtain ⟨w, sw, hw⟩ := h (fun x ↦ ∑' n, r n • u n x) (.of_contDiff st) <| .of_forall fun x ↦ by
    refine ((LinearMap.toContinuousLinearMap (M x).mulVecLin).map_tsum (sum x)).trans
      ((tsum_congr fun n ↦ ?_).trans tsum_zero)
    change M x *ᵥ (r n • u n x) = 0
    rw [Matrix.mulVec_smul, zero n x, smul_zero]
  obtain ⟨n, hn, hn'⟩ := (tends.eventually (sw.eventually.and
    (eventually_eventually_nhds.mpr hw))).exists
  refine ne n (fun x ↦ (r n)⁻¹ • w x) ((SmoothNear.const _).smul hn) ?_
  filter_upwards [hn', near n, Metric.ball_mem_nhds _ (div_pos (pos n) three_pos)] with x hx hx' hb
  rw [Matrix.mulVec_smul, hx, tsum_eq_single n fun m hm ↦ ?_, hx', smul_smul,
    inv_mul_cancel₀ (hr n).ne', one_smul]
  -- near the point with index `n` the other terms of the series vanish
  rw [far m x, smul_zero]
  by_contra! hm'
  rw [Metric.mem_ball] at hb
  have t₁ := dist_triangle_left (q n) p x
  have t₂ := dist_triangle x (q m) p
  have t₃ := dist_triangle_left (q m) p x
  have t₄ := dist_triangle x (q n) p
  rcases lt_or_gt_of_ne hm with hmn | hmn
  · linarith [lt m n hmn, pos n, pos m]
  · linarith [lt n m hmn, pos n, pos m]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {c : ℕ}

/-- A graded complex that is exact over the smooth germs at a point of the zero section is exact
over the smooth germs at all points of the fibre of the tube through this point. -/
theorem GradedComplex.smoothExact_of_zero [FiniteDimensional ℝ E] {K : GradedComplex V c} {s : V}
    (h : K.SmoothExact s 0) (y : Coord c) : K.SmoothExact s y := by
  intro i
  obtain ⟨zero, ex⟩ := exact_toGerm_iff.mp (h i)
  have ray : Tendsto (fun t : ℝ ↦ ((s : E), t • y)) (𝓝[≠] 0) (𝓝 ((s : E), (0 : Coord c))) := by
    have cont : Continuous fun t : ℝ ↦ ((s : E), t • y) := by fun_prop
    exact (cont.tendsto' 0 _ (by rw [zero_smul])).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨ex', zero'⟩, ht⟩ := ((ray.eventually (ex.eventually.and
    (eventually_eventually_nhds.mpr zero))).and self_mem_nhdsWithin).exists
  refine exact_toGerm_iff.mpr ⟨?_, .of_smul (K.homogeneous i) (K.homogeneous (i + 1)) ht ex'⟩
  -- the product of the matrices vanishes near `(s, y)` by the dilation law
  have cont : Continuous fun x : E × Coord c ↦ (x.1, t • x.2) := by fun_prop
  filter_upwards [cont.continuousAt.eventually zero'] with x hx
  ext k l
  have entry := congrFun (congrFun hx k) l
  simp only [Matrix.mul_apply, valueMatrix_dilate (K.homogeneous i),
    valueMatrix_dilate (K.homogeneous (i + 1)), Matrix.zero_apply] at entry ⊢
  have factor : t ^ (K.weight (i + 2) l - K.weight i k) ≠ 0 := zpow_ne_zero _ ht
  refine (mul_eq_zero.mp (Eq.trans ?_ entry)).resolve_left factor
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_mul_mul_comm, ← zpow_add₀ ht]
  congr 2
  lia

/-- Let a graded complex be exact over the smooth germs at the point `(s₀, 0)` of the zero section.
Then it is exact over the smooth germs at all points of the tube over a neighborhood of `s₀`. -/
theorem GradedComplex.exists_smoothExact_of_zero [FiniteDimensional ℝ E] {K : GradedComplex V c}
    {s₀ : V} (h : K.SmoothExact s₀ 0) : ∃ V' : Opens E, (s₀ : E) ∈ V' ∧
      ∀ (s : V) (y : Coord c), (s : E) ∈ V' → K.SmoothExact s y := by
  have all : ∀ᶠ q in 𝓝 ((s₀ : E), (0 : Coord c)), ∀ i ∈ Finset.range K.length,
      ExactNear (valueMatrix (K.d i)) (valueMatrix (K.d (i + 1))) q ∧
        ∀ᶠ x in 𝓝 q, valueMatrix (K.d i) x * valueMatrix (K.d (i + 1)) x = 0 :=
    (Finset.eventually_all _).mpr fun i _ ↦
      (exact_toGerm_iff.mp (h i)).2.eventually.and
        (eventually_eventually_nhds.mpr (exact_toGerm_iff.mp (h i)).1)
  have cont : Continuous fun s : E ↦ (s, (0 : Coord c)) := by fun_prop
  obtain ⟨S, sub, hS, hs⟩ := eventually_nhds_iff.mp ((cont.tendsto (s₀ : E)).eventually all)
  refine ⟨⟨S, hS⟩, hs, fun s y hy ↦ smoothExact_of_zero (fun i ↦ ?_) y⟩
  by_cases hi : i < K.length
  · have h' := sub s hy i (Finset.mem_range.mpr hi)
    exact exact_toGerm_iff.mpr ⟨h'.2, h'.1⟩
  -- beyond the length the terms are zero
  · have : IsEmpty (Fin (K.rank (i + 1))) := by
      rw [K.rank_eq_zero (i + 1) (by lia)]
      infer_instance
    intro z
    rw [Subsingleton.elim z 0, Matrix.mulVec_zero]
    exact iff_of_true rfl ⟨0, Subsingleton.elim _ _⟩

end Resolution
