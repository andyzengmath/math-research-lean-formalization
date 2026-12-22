module

public import GlobalResolutions.TwistFramed

@[expose] public section

/-!
# Normal convergence under changes of bar terms

A finite list of possible changes can have a different infinite index set
for each change. Finite partial sums in this disjoint union decompose by
taking their preimages in the individual families.
-/

open Set Filter
open scoped ContDiff

namespace GlobalResolutions.Kernel.Twist.Normal

variable {E A I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] {P : Set E}
    {t u : I → E → A} {s v : E → A}

/-- Termwise equality on the parameter set suffices at every derivative order. -/
theorem congr_terms (h : Normal P t s) (he : ∀ i, EqOn (t i) (u i) P) :
    Normal P u s := by
  refine ⟨fun i => (h.term_smooth i).congr (he i).symm, h.smooth, ?_, ?_⟩
  · intro K hKP hK m
    exact (h.summable_sup_norm K hKP hK m).congr fun i =>
      iSup_congr fun x => congrArg norm ((he i).iteratedFDerivWithin m (hKP x.property))
  · intro K hKP hK m
    exact (h.uniform K hKP hK m).congr <| Eventually.of_forall fun _ _ hx =>
      Finset.sum_congr rfl fun i _ => (he i).iteratedFDerivWithin m (hKP hx)

/-- Remove any set of identically zero terms, including discarded empty ends of cuts. -/
theorem subtype (h : Normal P t s) (q : I → Prop) (hz : ∀ i, ¬ q i → t i = 0) :
    Normal P (fun i : Subtype q => t i.val) s := by
  classical
  refine ⟨fun _ => h.term_smooth _, h.smooth, fun K hKP hK m =>
    (h.summable_sup_norm K hKP hK m).subtype q, ?_⟩
  intro K hKP hK m W hW
  obtain ⟨b, hb⟩ := eventually_atTop.mp (h.uniform K hKP hK m W hW)
  filter_upwards [eventually_ge_atTop (b.subtype q)] with c hc x hx
  specialize hb (c.image Subtype.val ∪ b) Finset.subset_union_right x hx
  dsimp only at hb
  rw [← Finset.sum_subset Finset.subset_union_left ?_,
    Finset.sum_image Subtype.val_injective.injOn] at hb
  · exact hb
  · intro i hi hnot
    have hib := (Finset.mem_union.mp hi).resolve_left hnot
    have hn : ¬ q i := fun hq => hnot (Finset.mem_image.mpr
      ⟨⟨i, hq⟩, hc (Finset.mem_subtype.mpr hib), rfl⟩)
    rw [hz i hn, iteratedFDerivWithin_zero, Pi.zero_apply]

theorem smul (h : Normal P t s) (hP : UniqueDiffOn ℝ P) (c : ℝ) :
    Normal P (fun i x => c • t i x) (fun x => c • s x) :=
  h.map hP (c • ContinuousLinearMap.id ℝ A)

/-- Add contributions with the same index before taking partial sums. -/
theorem add (h : Normal P t s) (k : Normal P u v) (hP : UniqueDiffOn ℝ P) :
    Normal P (fun i x => t i x + u i x) (fun x => s x + v x) := by
  have deriv {f g : E → A} (hf : ContDiffOn ℝ ∞ f P) (hg : ContDiffOn ℝ ∞ g P)
      (m : ℕ) {x : E} (hx : x ∈ P) :
      iteratedFDerivWithin ℝ m (fun y => f y + g y) P x =
        iteratedFDerivWithin ℝ m f P x + iteratedFDerivWithin ℝ m g P x :=
    fun_iteratedFDerivWithin_add_apply ((hf _ hx).of_le (by simp))
      ((hg _ hx).of_le (by simp)) hP hx
  refine ⟨fun i => (h.term_smooth i).add (k.term_smooth i), h.smooth.add k.smooth, ?_, ?_⟩
  · intro K hKP hK m
    have bound {f : E → A} (hf : ContDiffOn ℝ ∞ f P) (x : K) :
        ‖iteratedFDerivWithin ℝ m f P x‖ ≤ ⨆ y : K, ‖iteratedFDerivWithin ℝ m f P y‖ := by
      let := isCompact_iff_compactSpace.mp hK
      have hc := hf.continuousOn_iteratedFDerivWithin (m := m) (by simp) hP
      exact le_ciSup (isCompact_range (hc.norm.mono hKP).domRestrict).bddAbove x
    refine Summable.of_nonneg_of_le (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) ?_
      ((h.summable_sup_norm K hKP hK m).add (k.summable_sup_norm K hKP hK m))
    intro i
    refine Real.iSup_le (fun x => ?_) (add_nonneg
      (Real.iSup_nonneg fun _ => norm_nonneg _) (Real.iSup_nonneg fun _ => norm_nonneg _))
    rw [deriv (h.term_smooth i) (k.term_smooth i) m (hKP x.property)]
    exact (norm_add_le _ _).trans
      (add_le_add (bound (h.term_smooth i) x) (bound (k.term_smooth i) x))
  · intro K hKP hK m
    have ht := (h.uniform K hKP hK m).add (k.uniform K hKP hK m)
    refine (ht.congr_right ?_).congr (Eventually.of_forall ?_)
    · intro x hx
      exact (deriv h.smooth k.smooth m (hKP hx)).symm
    · intro b x hx
      dsimp only [Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ =>
        (deriv (h.term_smooth i) (k.term_smooth i) m (hKP hx)).symm

/-- Combine finitely many normally convergent families. The inner indices
may be infinite or empty, and the partial sums run over all finite subsets. -/
theorem sigma [Fintype I] {J : I → Type*} {v : (i : I) → J i → E → A} {V : I → E → A}
    (h : ∀ i, Normal P (v i) (V i)) (hP : UniqueDiffOn ℝ P) :
    Normal P (fun z : Sigma J => v z.1 z.2) (fun x => ∑ i, V i x) := by
  classical
  refine ⟨fun z => (h z.1).term_smooth z.2, ContDiffOn.sum (fun i _ => (h i).smooth), ?_, ?_⟩
  · intro K hKP hK m
    exact (summable_sigma_of_nonneg (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _)).mpr
      ⟨fun i => (h i).summable_sup_norm K hKP hK m, Summable.of_finite⟩
  · intro K hKP hK m
    let D (z : Sigma J) := iteratedFDerivWithin ℝ m (v z.1 z.2) P
    let partialSum (i : I) (b : Finset (Sigma J)) (x : E) :=
      ∑ j ∈ b.preimage (Sigma.mk i) sigma_mk_injective.injOn, D ⟨i, j⟩ x
    have ht (i : I) : TendstoUniformlyOn (partialSum i)
        (iteratedFDerivWithin ℝ m (V i) P) atTop K :=
      fun W hW => (tendsto_finset_preimage_atTop_atTop sigma_mk_injective).eventually
        ((h i).uniform K hKP hK m W hW)
    have hu (a : Finset I) : TendstoUniformlyOn (fun b x => ∑ i ∈ a, partialSum i b x)
        (fun x => ∑ i ∈ a, iteratedFDerivWithin ℝ m (V i) P x) atTop K := by
      induction a using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact tendsto_const_nhds.tendstoUniformlyOn_const K
      | @insert i a hi ih =>
        simp only [Finset.sum_insert hi]
        exact (ht i).add ih
    refine ((hu Finset.univ).congr_right ?_).congr (Eventually.of_forall ?_)
    · intro x hx
      exact (iteratedFDerivWithin_fun_sum_apply hP (hKP hx)
        (fun i _ => ((h i).smooth x (hKP hx)).of_le (by simp))).symm
    · intro b x hx
      simpa only [Finset.sigma_preimage_mk, Finset.mem_univ, Finset.filter_true] using
        (Finset.sum_sigma Finset.univ
          (fun i => b.preimage (Sigma.mk i) sigma_mk_injective.injOn)
          (fun z => D z x)).symm

end GlobalResolutions.Kernel.Twist.Normal
