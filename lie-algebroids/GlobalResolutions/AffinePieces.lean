module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Affine pieces of time maps

Two affine functions have a fixed local order almost everywhere. Their coincidence
set is either the entire space or a Haar-null affine subspace. This lets finite
maxima and minima retain finitely many possible derivatives, even when some of
the original functions coincide.
-/

open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

noncomputable section

namespace GlobalResolutions.Kernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} {f g : E → ℝ}

/-- Near almost every point the function agrees with one of finitely many affine maps. -/
def AffinePieces (μ : Measure E) (f : E → ℝ) : Prop :=
  ∃ s : Finset (ℝ × (E →L[ℝ] ℝ)), ∀ᵐ x ∂μ,
    ∃ p ∈ s, f =ᶠ[𝓝 x] (fun y => p.1 + p.2 y)

namespace AffinePieces

theorem affine (μ : Measure E) (b : ℝ) (L : E →L[ℝ] ℝ) :
    AffinePieces μ (fun x => b + L x) :=
  ⟨{(b, L)}, Eventually.of_forall fun _ =>
    ⟨(b, L), Finset.mem_singleton_self _, EventuallyEq.rfl⟩⟩

@[simp] theorem const (μ : Measure E) (c : ℝ) : AffinePieces μ (fun _ => c) := by
  simpa using affine μ c 0

@[simp] theorem linear (μ : Measure E) (L : E →L[ℝ] ℝ) : AffinePieces μ (fun x => L x) := by
  simpa using affine μ 0 L

/-- All derivatives away from the exceptional set belong to a fixed finite set. -/
theorem ae_fderiv (hf : AffinePieces μ f) :
    ∃ s : Finset (E →L[ℝ] ℝ), ∀ᵐ x ∂μ, DifferentiableAt ℝ f x ∧ fderiv ℝ f x ∈ s := by
  classical
  obtain ⟨s, hs⟩ := hf
  refine ⟨s.image Prod.snd, ?_⟩
  filter_upwards [hs] with x hx
  obtain ⟨p, hp, he⟩ := hx
  have h : HasFDerivAt f p.2 x := he.hasFDerivAt_iff.mpr (p.2.hasFDerivAt.const_add p.1)
  exact ⟨h.differentiableAt, Finset.mem_image.mpr ⟨p, hp, h.fderiv.symm⟩⟩

/-- Combine finitely many scalar slope sets by taking their Cartesian product. -/
theorem ae_fderiv_pi {ι : Type*} [Fintype ι] (f : E → ι → ℝ)
    (h : ∀ i, AffinePieces μ (fun x => f x i)) :
    ∃ s : Finset (E →L[ℝ] (ι → ℝ)), ∀ᵐ x ∂μ, DifferentiableAt ℝ f x ∧ fderiv ℝ f x ∈ s := by
  classical
  choose s hs using fun i => (h i).ae_fderiv
  refine ⟨(Fintype.piFinset s).image ContinuousLinearMap.pi, ?_⟩
  filter_upwards [ae_all_iff.mpr hs] with x hx
  let D (i : ι) := fderiv ℝ (fun y => f y i) x
  have hd : HasFDerivAt f (ContinuousLinearMap.pi D) x :=
    hasFDerivAt_pi.mpr fun i => (hx i).1.hasFDerivAt
  exact ⟨hd.differentiableAt, Finset.mem_image.mpr
    ⟨D, Fintype.mem_piFinset.mpr (fun i => (hx i).2), hd.fderiv.symm⟩⟩

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

private theorem ae_compare (p q : ℝ × (E →L[ℝ] ℝ)) :
    ∀ᵐ x ∂μ, ((fun y => p.1 + p.2 y) ≤ᶠ[𝓝 x] (fun y => q.1 + q.2 y)) ∨
      ((fun y => q.1 + q.2 y) ≤ᶠ[𝓝 x] (fun y => p.1 + p.2 y)) := by
  let H := ({q.1 - p.1} : AffineSubspace ℝ ℝ).comap (p.2 - q.2).toLinearMap.toAffineMap
  have memH (x : E) : x ∈ H ↔ p.1 + p.2 x = q.1 + q.2 x := by
    rw [AffineSubspace.mem_comap, AffineSubspace.mem_singleton_iff]
    change p.2 x - q.2 x = q.1 - p.1 ↔ _
    rw [sub_eq_sub_iff_add_eq_add, add_comm (p.2 x)]
  by_cases h : H = ⊤
  · exact Eventually.of_forall fun _ => Or.inl <| Eventually.of_forall fun y =>
      ((memH y).mp (by simp [h])).le
  have hp := p.2.continuous.const_add p.1
  have hq := q.2.continuous.const_add q.1
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (addHaar_affineSubspace μ H h)] with x hx
  rcases lt_or_gt_of_ne (mt (memH x).mpr hx) with hlt | hgt
  · exact Or.inl ((hp.continuousAt.eventually_lt hq.continuousAt hlt).mono fun _ hy => hy.le)
  · exact Or.inr ((hq.continuousAt.eventually_lt hp.continuousAt hgt).mono fun _ hy => hy.le)

private theorem select (hf : AffinePieces μ f) (hg : AffinePieces μ g) {h : E → ℝ}
    (choose : ∀ x, f ≤ᶠ[𝓝 x] g ∨ g ≤ᶠ[𝓝 x] f → h =ᶠ[𝓝 x] f ∨ h =ᶠ[𝓝 x] g) :
    AffinePieces μ h := by
  classical
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨s ∪ t, ?_⟩
  have cmp := ae_all_iff.mpr fun p : s =>
    ae_all_iff.mpr fun q : t => ae_compare (μ := μ) p q
  filter_upwards [hs, ht, cmp] with x hfx hgx hx
  obtain ⟨p, hp, he⟩ := hfx
  obtain ⟨q, hq, he'⟩ := hgx
  have hor := (hx ⟨p, hp⟩ ⟨q, hq⟩).imp
    (fun hle => he.le.trans (hle.trans he'.symm.le))
    (fun hle => he'.le.trans (hle.trans he.symm.le))
  rcases choose x hor with h₁ | h₂
  · exact ⟨p, Finset.mem_union_left _ hp, h₁.trans he⟩
  · exact ⟨q, Finset.mem_union_right _ hq, h₂.trans he'⟩

theorem max (hf : AffinePieces μ f) (hg : AffinePieces μ g) :
    AffinePieces μ (fun x => max (f x) (g x)) := by
  apply hf.select hg
  rintro x (h | h)
  · exact Or.inr (h.mono fun _ hy => max_eq_right hy)
  · exact Or.inl (h.mono fun _ hy => max_eq_left hy)

theorem min (hf : AffinePieces μ f) (hg : AffinePieces μ g) :
    AffinePieces μ (fun x => min (f x) (g x)) := by
  apply hf.select hg
  rintro x (h | h)
  · exact Or.inl (h.mono fun _ hy => min_eq_left hy)
  · exact Or.inr (h.mono fun _ hy => min_eq_right hy)

theorem sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, AffinePieces μ (f i)) :
    AffinePieces μ (fun x => s.sup' hs (fun i => f i x)) := by
  simp_rw [← Finset.sup'_apply]
  exact Finset.sup'_induction hs f (p := AffinePieces μ) (fun _ h _ h' => h.max h') hf

end AffinePieces

end GlobalResolutions.Kernel
