module

public import GlobalResolutions.ProductMajorant

@[expose] public section

/-!
# Differentiating products of normally convergent kernel series

The Leibniz estimate reduces each derivative bound to finitely many products
of single-series majorants. The double sum runs over all pairs, keeping the
two factors in their given order.
-/

open Filter Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.NormalSeries.DerivativeBoundsOn

/-- For a countably generated filter it suffices to test convergence along sequences.
A convergent sequence and its limit form a compact set, and a closed ball inside
the chart cuts away any terms outside the chart. -/
private theorem locally_uniform_of_compact {ι E F : Type*} [PseudoMetricSpace E] [UniformSpace F]
    {U : Set E} {l : Filter ι} [l.IsCountablyGenerated] {u : ι → E → F} {v : E → F}
    (hU : IsOpen U) (h : ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn u v l K) :
    TendstoLocallyUniformlyOn u v l U := by
  refine hU.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun x hx =>
    tendsto_iff_seq_tendsto.mpr fun a ha => ?_
  rw [tendsto_prod_iff'] at ha
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have hc := h _ (inter_subset_right.trans hsub)
    (ha.2.isCompact_insert_range.inter_right Metric.isClosed_closedBall)
  apply (tendstoUniformlyOn_iff_tendsto.mp hc).comp
  refine tendsto_prod_iff'.mpr ⟨ha.1, tendsto_principal.mpr ?_⟩
  filter_upwards [ha.2.eventually (Metric.closedBall_mem_nhds x hr)] with n hn
  exact ⟨mem_insert_of_mem _ (mem_range_self n), hn⟩

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] {U K : Set E} {f g : ℕ → E → A}
    (bf : DerivativeBoundsOn f U) (bg : DerivativeBoundsOn g U) (hU : IsOpen U)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U) (hg : ∀ n, ContDiffOn ℝ ∞ (g n) U)

include bf bg hU hf hg

private theorem product_derivative_bound (hKU : K ⊆ U) (hK : IsCompact K) (m : ℕ) :
    ∃ M : ℕ × ℕ → ℝ, Summable M ∧ 0 ≤ M ∧ ∀ p x, x ∈ K →
      ‖iteratedFDeriv ℝ m (fun y => f p.1 y * g p.2 y) x‖ ≤ M p := by
  choose C B hC boundF using bf K hKU hK
  choose D P hD boundG using bg K hKU hK
  let F (j : ℕ) := majorant (C j) (B j)
  let G (j : ℕ) := majorant (D j) (P j)
  have hF (j) : 0 ≤ F j := majorant_nonneg (hC j) _
  have hG (j) : 0 ≤ G j := majorant_nonneg (hD j) _
  obtain ⟨M, hM, hM₀, bound⟩ := product_majorant hU.uniqueDiffOn hKU hf hg
    (fun j => summable_majorant (hC j) (B j)) (fun j => summable_majorant (hD j) (P j)) hF hG
    (fun j i x hx => by
      rw [iteratedFDerivWithin_of_isOpen j hU (hKU hx)]
      exact boundF j i x hx)
    (fun j i x hx => by
      rw [iteratedFDerivWithin_of_isOpen j hU (hKU hx)]
      exact boundG j i x hx) m
  refine ⟨M, hM, hM₀, fun p x hx => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen m hU (hKU hx)]
  exact bound p x hx

/-- Absolute normal convergence at any derivative order, including on an empty compact set. -/
theorem summable_sup_norm_iteratedFDeriv_mul (hKU : K ⊆ U) (hK : IsCompact K) (m : ℕ) :
    Summable fun p : ℕ × ℕ => ⨆ x : K,
      ‖iteratedFDeriv ℝ m (fun y => f p.1 y * g p.2 y) x‖ := by
  obtain ⟨M, hM, hM₀, bound⟩ := product_derivative_bound bf bg hU hf hg hKU hK m
  exact .of_nonneg_of_le (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _)
    (fun p => Real.iSup_le (fun x => bound p x x.property) (hM₀ p)) hM

variable [CompleteSpace A]

/-- The derivative series converges uniformly over arbitrary finite subsets of pairs. -/
theorem tendstoUniformlyOn_tsum_iteratedFDeriv_mul (hKU : K ⊆ U) (hK : IsCompact K) (m : ℕ) :
    TendstoUniformlyOn
      (fun t : Finset (ℕ × ℕ) => fun x => ∑ p ∈ t,
        iteratedFDeriv ℝ m (fun y => f p.1 y * g p.2 y) x)
      (fun x => ∑' p : ℕ × ℕ, iteratedFDeriv ℝ m (fun y => f p.1 y * g p.2 y) x) atTop K := by
  obtain ⟨M, hM, _, bound⟩ := product_derivative_bound bf bg hU hf hg hKU hK m
  exact tendstoUniformlyOn_tsum hM bound

private theorem hasFDerivAt_tsum_iterated_mul (m : ℕ) {x : E} (hx : x ∈ U) :
    let v := fun p : ℕ × ℕ => iteratedFDeriv ℝ m (fun y => f p.1 y * g p.2 y)
    HasFDerivAt (fun y => ∑' p, v p y) (∑' p, fderiv ℝ (v p) x) x := by
  intro v
  refine hasFDerivAt_of_tendstoLocallyUniformlyOn
    (f := fun t : Finset (ℕ × ℕ) => fun y => ∑ p ∈ t, v p y)
    (f' := fun t y => ∑ p ∈ t, fderiv ℝ (v p) y)
    (g' := fun y => ∑' p, fderiv ℝ (v p) y) (l := atTop) hU ?_ ?_ ?_ hx
  · refine locally_uniform_of_compact hU fun K hKU hK => ?_
    obtain ⟨M, hM, _, bound⟩ := product_derivative_bound bf bg hU hf hg hKU hK (m + 1)
    refine tendstoUniformlyOn_tsum hM fun p z hz => ?_
    simp only [v, norm_fderiv_iteratedFDeriv]
    exact bound p z hz
  · intro t z hz
    refine HasFDerivAt.fun_sum fun p _ => ?_
    have hd := ((hf p.1).mul (hg p.2)).contDiffAt (hU.mem_nhds hz)
    exact (hd.differentiableAt_iteratedFDeriv (by simp)).hasFDerivAt
  · intro z hz
    exact (tendstoUniformlyOn_tsum_iteratedFDeriv_mul bf bg hU hf hg
      (singleton_subset_iff.mpr hz) isCompact_singleton m).tendsto_at (mem_singleton z)

/-- The product of the two sums may be differentiated term by term in the double series. -/
theorem iteratedFDeriv_tsum_mul (m : ℕ) :
    EqOn (iteratedFDeriv ℝ m (fun x => (∑' n, f n x) * ∑' n, g n x))
      (fun x => ∑' p : ℕ × ℕ, iteratedFDeriv ℝ m (fun y => f p.1 y * g p.2 y) x) U := by
  induction m with
  | zero =>
    intro x hx
    have hxu := singleton_subset_iff.mpr hx
    have hs := tsum_mul_tsum_of_summable_norm
      ((bf.values hxu isCompact_singleton).summable_norm (mem_singleton x))
      ((bg.values hxu isCompact_singleton).summable_norm (mem_singleton x))
    simp_rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    rw [hs]
    exact (continuousMultilinearCurryFin0 ℝ E A).symm.toContinuousLinearEquiv.map_tsum
  | succ m ih =>
    intro x hx
    simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    rw [(ih.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq,
      (hasFDerivAt_tsum_iterated_mul bf bg hU hf hg m hx).fderiv]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) A).symm
      |>.toContinuousLinearEquiv.map_tsum

/-- Uniform convergence of the differentiated double series to the derivative of the product. -/
theorem tendstoUniformlyOn_iteratedFDeriv_mul (hKU : K ⊆ U) (hK : IsCompact K) (m : ℕ) :
    TendstoUniformlyOn
      (fun t : Finset (ℕ × ℕ) => fun x => ∑ p ∈ t,
        iteratedFDeriv ℝ m (fun y => f p.1 y * g p.2 y) x)
      (iteratedFDeriv ℝ m (fun x => (∑' n, f n x) * ∑' n, g n x)) atTop K :=
  (tendstoUniformlyOn_tsum_iteratedFDeriv_mul bf bg hU hf hg hKU hK m).congr_right
    ((iteratedFDeriv_tsum_mul bf bg hU hf hg m).symm.mono hKU)

end GlobalResolutions.NormalSeries.DerivativeBoundsOn
