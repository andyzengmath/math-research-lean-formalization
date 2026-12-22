module

public import GlobalResolutions.TwistReindex

@[expose] public section

/-!
# Ordered products of normally convergent series

The Leibniz bound controls every pair of derivatives on compact sets.
Rectangles of finite partial sums identify the limit as the derivative
of the product. The majorant gives uniform convergence over all finite
sets of pairs, preserving the order of the two factors.
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace GlobalResolutions.Kernel.Twist.Normal

open NormalSeries

variable {E A I J L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] {P : Set E} {x : E}

section Limits

variable {l : Filter L} {u v : L → E → A} {F G : E → A}

private theorem derivative_error (hP : UniqueDiffOn ℝ P) (hx : x ∈ P)
    (hu : ∀ s, ContDiffOn ℝ ∞ (u s) P) (hF : ContDiffOn ℝ ∞ F P) (j : ℕ)
    (h : Tendsto (fun s => iteratedFDerivWithin ℝ j (u s) P x) l
      (𝓝 (iteratedFDerivWithin ℝ j F P x))) :
    Tendsto (fun s => ‖iteratedFDerivWithin ℝ j (fun y => u s y - F y) P x‖) l (𝓝 0) := by
  refine (tendsto_iff_norm_sub_tendsto_zero.mp h).congr fun s => ?_
  rw [fun_iteratedFDerivWithin_sub_apply ((hu s x hx).of_le (by simp))
    ((hF x hx).of_le (by simp)) hP hx]

private theorem derivative_product_zero (hP : UniqueDiffOn ℝ P) (hx : x ∈ P)
    (hu : ∀ s, ContDiffOn ℝ ∞ (u s) P) (hv : ∀ s, ContDiffOn ℝ ∞ (v s) P)
    (m : ℕ) (h : ∀ j : ℕ, Tendsto (fun s =>
      ‖iteratedFDerivWithin ℝ j (u s) P x‖ *
      ‖iteratedFDerivWithin ℝ (m - j) (v s) P x‖) l (𝓝 0)) :
    Tendsto (fun s => iteratedFDerivWithin ℝ m (fun y => u s y * v s y) P x) l (𝓝 0) := by
  refine squeeze_zero_norm (fun s =>
    norm_iteratedFDerivWithin_mul_le (hu s) (hv s) hP hx (by simp)) ?_
  have ht (j : ℕ) (_ : j ∈ Finset.range (m + 1)) :
      Tendsto (fun s => (m.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j (u s) P x‖ *
        ‖iteratedFDerivWithin ℝ (m - j) (v s) P x‖) l (𝓝 0) := by
    simpa only [mul_assoc, mul_zero] using (h j).const_mul (m.choose j : ℝ)
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum (a := fun _ => 0) (Finset.range (m + 1)) ht

/-- Expand the difference without commuting the factors. -/
private theorem derivative_product_limit (hP : UniqueDiffOn ℝ P) (hx : x ∈ P)
    (hu : ∀ s, ContDiffOn ℝ ∞ (u s) P) (hv : ∀ s, ContDiffOn ℝ ∞ (v s) P)
    (hF : ContDiffOn ℝ ∞ F P) (hG : ContDiffOn ℝ ∞ G P)
    (tu : ∀ j : ℕ, Tendsto (fun s => iteratedFDerivWithin ℝ j (u s) P x) l
      (𝓝 (iteratedFDerivWithin ℝ j F P x)))
    (tv : ∀ j : ℕ, Tendsto (fun s => iteratedFDerivWithin ℝ j (v s) P x) l
      (𝓝 (iteratedFDerivWithin ℝ j G P x))) (m : ℕ) :
    Tendsto (fun s => iteratedFDerivWithin ℝ m (fun y => u s y * v s y) P x) l
      (𝓝 (iteratedFDerivWithin ℝ m (fun y => F y * G y) P x)) := by
  have hl := derivative_product_zero (l := l) hP hx (fun s => (hu s).sub hF)
    (fun _ => hG) m (fun j => by
      simpa only [zero_mul] using (derivative_error hP hx hu hF j (tu j)).mul_const
        ‖iteratedFDerivWithin ℝ (m - j) G P x‖)
  have hr := derivative_product_zero (l := l) hP hx hu (fun s => (hv s).sub hG) m
    (fun j => by
      simpa only [mul_zero] using (tu j).norm.mul
        (derivative_error hP hx hv hG (m - j) (tv (m - j))))
  have hs := hl.add hr
  rw [zero_add] at hs
  refine tendsto_sub_nhds_zero_iff.mp (hs.congr fun s => ?_)
  have he : (fun y => (u s y - F y) * G y + u s y * (v s y - G y)) =
      fun y => u s y * v s y - F y * G y := by
    funext y
    rw [sub_mul, mul_sub, add_comm, sub_add_sub_cancel]
  rw [← fun_iteratedFDerivWithin_add_apply
    ((((hu s).sub hF).mul hG x hx).of_le (by simp))
    (((hu s).mul ((hv s).sub hG) x hx).of_le (by simp)) hP hx, he,
    fun_iteratedFDerivWithin_sub_apply (((hu s).mul (hv s) x hx).of_le (by simp))
      ((hF.mul hG x hx).of_le (by simp)) hP hx]

end Limits

variable {f : I → E → A} {g : J → E → A} {F G : E → A}

private theorem derivative_partial_sum (hf : Normal P f F) (hP : UniqueDiffOn ℝ P)
    (hx : x ∈ P) (j : ℕ) :
    Tendsto (fun s : Finset I => iteratedFDerivWithin ℝ j (fun y => ∑ i ∈ s, f i y) P x)
      atTop (𝓝 (iteratedFDerivWithin ℝ j F P x)) := by
  have ht : Tendsto (fun s : Finset I => ∑ i ∈ s, iteratedFDerivWithin ℝ j (f i) P x)
      atTop (𝓝 (iteratedFDerivWithin ℝ j F P x)) := hf.hasSum_derivative hx j
  exact ht.congr fun s => (iteratedFDerivWithin_fun_sum_apply hP hx
    (fun i (_ : i ∈ s) => (hf.term_smooth i x hx).of_le (by simp))).symm

private theorem derivative_rectangles (hf : Normal P f F) (hg : Normal P g G)
    (hP : UniqueDiffOn ℝ P) (hx : x ∈ P) (m : ℕ) :
    Tendsto (fun s : Finset I × Finset J => ∑ p ∈ s.1 ×ˢ s.2,
      iteratedFDerivWithin ℝ m (fun y => f p.1 y * g p.2 y) P x) atTop
        (𝓝 (iteratedFDerivWithin ℝ m (fun y => F y * G y) P x)) := by
  let u := fun (s : Finset I × Finset J) y => ∑ i ∈ s.1, f i y
  let v := fun (s : Finset I × Finset J) y => ∑ j ∈ s.2, g j y
  have hu (s) : ContDiffOn ℝ ∞ (u s) P :=
    ContDiffOn.sum fun i _ => hf.term_smooth i
  have hv (s) : ContDiffOn ℝ ∞ (v s) P :=
    ContDiffOn.sum fun j _ => hg.term_smooth j
  have hl : Tendsto (@Prod.fst (Finset I) (Finset J)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have hr : Tendsto (@Prod.snd (Finset I) (Finset J)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have ht := derivative_product_limit (l := atTop) hP hx hu hv hf.smooth hg.smooth
    (fun j => (derivative_partial_sum hf hP hx j).comp hl)
    (fun j => (derivative_partial_sum hg hP hx j).comp hr) m
  refine ht.congr fun s => ?_
  have he : (fun y => u s y * v s y) =
      fun y => ∑ p ∈ s.1 ×ˢ s.2, f p.1 y * g p.2 y := by
    funext y
    simp only [u, v, Finset.sum_product, Finset.sum_mul_sum]
  rw [he]
  exact iteratedFDerivWithin_fun_sum_apply hP hx
    (fun p _ => (((hf.term_smooth p.1).mul (hg.term_smooth p.2)) x hx).of_le (by simp))

/-- The ordered product of two normally convergent series converges normally
over the net of all finite subsets of pairs, with independent index types. -/
theorem mul [CompleteSpace A] (hf : Normal P f F) (hg : Normal P g G)
    (hP : UniqueDiffOn ℝ P) :
    Normal P (fun p : I × J => fun x => f p.1 x * g p.2 x) (fun x => F x * G x) := by
  have bound (K : Set E) (hKP : K ⊆ P) (hK : IsCompact K) (m : ℕ) :=
    product_majorant hP hKP hf.term_smooth hg.term_smooth
      (hf.summable_sup_norm K hKP hK) (hg.summable_sup_norm K hKP hK)
      (fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _)
      (fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _)
      (fun j i => norm_derivative_le_sup (hf.term_smooth i) hP hKP hK j)
      (fun j i => norm_derivative_le_sup (hg.term_smooth i) hP hKP hK j) m
  refine ⟨fun p => (hf.term_smooth p.1).mul (hg.term_smooth p.2),
    hf.smooth.mul hg.smooth, ?_, ?_⟩
  · intro K hKP hK m
    obtain ⟨M, hM, hm, hb⟩ := bound K hKP hK m
    exact .of_nonneg_of_le (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _)
      (fun p => Real.iSup_le (fun x => hb p x x.property) (hm p)) hM
  · intro K hKP hK m
    classical
    obtain ⟨M, hM, _, hb⟩ := bound K hKP hK m
    have ht := tendstoUniformlyOn_tsum hM hb
    have hc : Tendsto (fun s : Finset I × Finset J => s.1 ×ˢ s.2) atTop atTop := by
      refine tendsto_atTop_finset_of_monotone
        (fun _ _ h => Finset.product_subset_product h.1 h.2) ?_
      exact fun p => ⟨({p.1}, {p.2}), by simp⟩
    refine ht.congr_right fun x hx => ?_
    exact tendsto_nhds_unique ((ht.tendsto_at hx).comp hc)
      (derivative_rectangles hf hg hP (hKP hx) m)

end GlobalResolutions.Kernel.Twist.Normal
