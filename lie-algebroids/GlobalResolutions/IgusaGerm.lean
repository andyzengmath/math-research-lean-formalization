module

public import GlobalResolutions.AffinePieces

@[expose] public section

/-!
# Local stabilization of scalar cutoffs

At almost every point where the two functions agree, they agree on a
neighborhood. On a strict comparison the cutoff eventually selects the
same branch as the positive part.
-/

open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace GlobalResolutions.Kernel.AffinePieces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f g : E → ℝ}

private theorem ae_affine_eq (p q : ℝ × (E →L[ℝ] ℝ)) :
    ∀ᵐ x ∂μ, p.1 + p.2 x = q.1 + q.2 x →
      (fun y => p.1 + p.2 y) = (fun y => q.1 + q.2 y) := by
  let H := ({q.1 - p.1} : AffineSubspace ℝ ℝ).comap (p.2 - q.2).toLinearMap.toAffineMap
  have memH (x : E) : x ∈ H ↔ p.1 + p.2 x = q.1 + q.2 x := by
    rw [AffineSubspace.mem_comap, AffineSubspace.mem_singleton_iff]
    change p.2 x - q.2 x = q.1 - p.1 ↔ _
    rw [sub_eq_sub_iff_add_eq_add, add_comm (p.2 x)]
  by_cases h : H = ⊤
  · exact Eventually.of_forall fun _ _ => funext fun y => (memH y).mp (by simp [h])
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (addHaar_affineSubspace μ H h)] with x hx
  exact fun he => (hx ((memH x).mpr he)).elim

/-- Almost every point of equality lies in an open set of equality. -/
theorem ae_eq_germ (hf : AffinePieces μ f) (hg : AffinePieces μ g) :
    ∀ᵐ x ∂μ, f x = g x → f =ᶠ[𝓝 x] g := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  have hall := ae_all_iff.mpr fun p : s =>
    ae_all_iff.mpr fun q : t => ae_affine_eq (μ := μ) p q
  filter_upwards [hs, ht, hall] with x hfx hgx hx
  obtain ⟨p, hp, he⟩ := hfx
  obtain ⟨q, hq, he'⟩ := hgx
  intro h
  have heq := hx ⟨p, hp⟩ ⟨q, hq⟩ (he.eq_of_nhds.symm.trans (h.trans he'.eq_of_nhds))
  exact he.trans ((EventuallyEq.of_eq heq).trans he'.symm)

/-- Shrinking the transition interval gives eventual equality of the local functions. -/
theorem ae_cutoff (hf : AffinePieces μ f) (hg : AffinePieces μ g) (c : ℕ → ℝ → ℝ)
    (hn : ∀ n {u}, u ≤ 0 → c n u = 0)
    (hp : ∀ {n : ℕ} {u : ℝ}, 1 ≤ ((n : ℝ) + 1) * u → c n u = u) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      (fun y => c n (f y - g y)) =ᶠ[𝓝 x] (fun y => Max.max 0 (f y - g y)) := by
  obtain ⟨_, hdf⟩ := hf.ae_fderiv
  obtain ⟨_, hdg⟩ := hg.ae_fderiv
  filter_upwards [hdf, hdg, hf.ae_eq_germ hg] with x hfx hgx he
  have hfc := hfx.1.continuousAt
  have hgc := hgx.1.continuousAt
  rcases le_or_gt (f x) (g x) with h | h
  · have hle : f ≤ᶠ[𝓝 x] g := by
      rcases h.lt_or_eq with hlt | heq
      · exact (hfc.eventually_lt hgc hlt).mono fun _ hy => hy.le
      · exact (he heq).le
    refine Eventually.of_forall fun n => ?_
    filter_upwards [hle] with y hy
    rw [hn n (sub_nonpos.mpr hy), max_eq_left (sub_nonpos.mpr hy)]
  · have hpos := sub_pos.mpr h
    have ht := tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
    filter_upwards [(ht.atTop_mul_const hpos).eventually (eventually_gt_atTop 1)] with n h₁
    have hd : ContinuousAt (fun y => f y - g y) x := hfc.sub hgc
    filter_upwards [hd.eventually_const_lt hpos,
      (hd.const_mul ((n : ℝ) + 1)).eventually_const_lt h₁] with y hy hy'
    rw [hp hy'.le, max_eq_right hy.le]

end GlobalResolutions.Kernel.AffinePieces
