module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Interval calculus for the cohesive cylinder

Time is restricted to a closed interval. Integration from any basepoint in
that interval gives a primitive with the correct one-sided derivatives.
For a complex of real Banach spaces with continuous linear differentials,
the two components of the Hom contraction are computed at every time.
-/

open Set MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace GlobalResolutions.Cohesive

variable {a b l t : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}

/-- Oriented interval integration based at `a`. -/
def primitive (a : ℝ) (f : ℝ → E) (t : ℝ) : E := ∫ z in a..t, f z

@[simp] theorem primitive_base (a : ℝ) (f : ℝ → E) : primitive a f a = 0 := by
  simp [primitive]

variable [CompleteSpace E]

/-- Extend the integrand by its endpoint values to apply FTC-1, then restrict back. -/
theorem primitive_hasDerivWithinAt (hf : ContinuousOn f (Icc l b)) (ha : a ∈ Icc l b)
    (ht : t ∈ Icc l b) : HasDerivWithinAt (primitive a f) (f t) (Icc l b) t := by
  let g := IccExtend (ha.1.trans ha.2) ((Icc l b).domRestrict f)
  have hg : Continuous g := continuous_IccExtend_iff.mpr hf.domRestrict
  have hfg : EqOn f g (Icc l b) := by
    intro z hz
    exact (IccExtend_of_mem (ha.1.trans ha.2) ((Icc l b).domRestrict f) hz).symm
  have he : EqOn (primitive a f) (primitive a g) (Icc l b) :=
    fun _ hz => intervalIntegral.integral_congr (hfg.mono (uIcc_subset_Icc ha hz))
  rw [hfg ht]
  exact (hg.integral_hasStrictDerivAt a t).hasDerivAt.hasDerivWithinAt.congr
    (fun _ hz => he hz) (he ht)

theorem primitive_smooth (hlb : l < b) (hf : ContDiffOn ℝ ∞ f (Icc l b))
    (ha : a ∈ Icc l b) : ContDiffOn ℝ ∞ (primitive a f) (Icc l b) := by
  have hu := uniqueDiffOn_Icc hlb
  have hd := fun z (hz : z ∈ Icc l b) => primitive_hasDerivWithinAt hf.continuousOn ha hz
  rw [contDiffOn_infty_iff_derivWithin hu]
  exact ⟨fun z hz => (hd z hz).differentiableWithinAt,
    hf.congr fun z hz => (hd z hz).derivWithin (hu z hz)⟩

/-- A closed submodule contains the integral when it contains the integrand.
The integral is taken in the submodule and mapped back by its linear isometry. -/
theorem primitive_mem (L : Submodule ℝ E) (hL : IsClosed (L : Set E))
    (hf : ∀ z ∈ Icc l b, f z ∈ L) (ha : a ∈ Icc l b) (ht : t ∈ Icc l b) :
    primitive a f t ∈ L := by
  let : CompleteSpace L := @IsClosed.completeSpace_coe E _ _ (L : Set E) hL
  let g : ℝ → L := IccExtend (ha.1.trans ha.2) fun z => ⟨f z, hf z z.property⟩
  have he : EqOn f (fun x => L.subtypeₗᵢ (g x)) (Icc l b) := by
    intro x hx
    dsimp only [g]
    rw [IccExtend_of_mem _ _ hx]
    rfl
  rw [primitive, intervalIntegral.integral_congr (he.mono (uIcc_subset_Icc ha ht)),
    LinearIsometry.intervalIntegral_comp_comm]
  exact (∫ z in a..t, g z).property

/-- FTC-2 using the derivative within the original interval, with either orientation. -/
theorem primitive_derivWithin (hlb : l < b) (hf : ContDiffOn ℝ 1 f (Icc l b))
    (ha : a ∈ Icc l b) (ht : t ∈ Icc l b) :
    primitive a (derivWithin f (Icc l b)) t = f t - f a := by
  have hsub := uIcc_subset_Icc ha ht
  have hd := hf.continuousOn_derivWithin (uniqueDiffOn_Icc hlb) le_rfl
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right (hf.continuousOn.mono hsub) _
    (hd.mono hsub).intervalIntegrable
  intro z hz
  have hm : Icc l b ∈ 𝓝 z := Filter.mem_of_superset (Icc_mem_nhds hz.1 hz.2) hsub
  have hdiff := hf.differentiableOn one_ne_zero z (hsub (mem_Icc_of_Ioo hz))
  exact (hdiff.hasDerivWithinAt.hasDerivAt hm).hasDerivWithinAt

end GlobalResolutions.Cohesive

namespace GlobalResolutions.Cohesive.Cylinder

variable {P E F G : Type*} [NormedAddCommGroup P] [NormedAddCommGroup E]
  [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ P] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

/-- Two consecutive differentials act on a pair representing `c + dt k`. -/
def D (s : Set ℝ) (d : E →L[ℝ] F) (d' : F →L[ℝ] G) (x : (ℝ → F) × (ℝ → E)) :
    (ℝ → G) × (ℝ → F) :=
  (fun t => d' (x.1 t), fun t => derivWithin x.1 s t - d (x.2 t))

/-- Integrate the coefficient of `dt` and set the new `dt` component to zero. -/
def H (a : ℝ) (x : (ℝ → F) × (ℝ → E)) : (ℝ → E) × (ℝ → P) := (primitive a x.2, 0)

/-- Evaluate both components of a family at one time. -/
def value (x : (ℝ → F) × (ℝ → E)) (t : ℝ) : F × E := (x.1 t, x.2 t)

variable {s : Set ℝ} {a b l t : ℝ}

/-- Squaring the cylinder differential cancels the two time derivatives. -/
theorem D_sq (dPrev : P →L[ℝ] E) (d : E →L[ℝ] F) (d' : F →L[ℝ] G)
    (hd : ∀ y, d (dPrev y) = 0) (hd' : ∀ y, d' (d y) = 0)
    (x : (ℝ → E) × (ℝ → P)) (hx : DifferentiableOn ℝ x.1 s)
    (hs : UniqueDiffOn ℝ s) (ht : t ∈ s) :
    value (D s d d' (D s dPrev d x)) t = 0 := by
  have he : derivWithin (fun z => d (x.1 z)) s t = d (derivWithin x.1 s t) :=
    (d.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht).hasDerivWithinAt).derivWithin (hs t ht)
  change (d' (d (x.1 t)), derivWithin (fun z => d (x.1 z)) s t -
    d (derivWithin x.1 s t - dPrev (x.2 t))) = (0, 0)
  rw [hd', he, map_sub, hd, sub_zero, sub_self]

variable [CompleteSpace E] [CompleteSpace F]

/-- The Hom cylinder identity `D H + H D = id - const ∘ evalₐ`.
Only continuous linearity of the base differential is used here. -/
theorem contraction (dPrev : P →L[ℝ] E) (d : E →L[ℝ] F) (d' : F →L[ℝ] G)
    (x : (ℝ → F) × (ℝ → E)) (hlb : l < b) (ha : a ∈ Icc l b) (ht : t ∈ Icc l b)
    (hc : ContDiffOn ℝ 1 x.1 (Icc l b)) (hk : ContinuousOn x.2 (Icc l b)) :
    value (D (Icc l b) dPrev d (H a x) + H a (D (Icc l b) d d' x)) t =
      value x t - (x.1 a, 0) := by
  have hsub := uIcc_subset_Icc ha ht
  have hdc := hc.continuousOn_derivWithin (uniqueDiffOn_Icc hlb) le_rfl
  have hdk : ContinuousOn (fun z => d (x.2 z)) (Icc l b) := d.continuous.comp_continuousOn hk
  apply Prod.ext
  · change d (primitive a x.2 t) + primitive a
      (fun z => derivWithin x.1 (Icc l b) z - d (x.2 z)) t = x.1 t - x.1 a
    have he := primitive_derivWithin hlb hc ha ht
    simp only [primitive] at he ⊢
    rw [intervalIntegral.integral_sub (hdc.mono hsub).intervalIntegrable
      (hdk.mono hsub).intervalIntegrable, he,
      d.intervalIntegral_comp_comm (hk.mono hsub).intervalIntegrable]
    abel
  · change derivWithin (primitive a x.2) (Icc l b) t - dPrev 0 + 0 = x.2 t - 0
    rw [(primitive_hasDerivWithinAt hk ha ht).derivWithin (uniqueDiffOn_Icc hlb t ht),
      map_zero, add_zero]

end GlobalResolutions.Cohesive.Cylinder
