module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Order.Filter.Germ.Basic

/-!
# Ordinary rings of smooth functions and germs

We use real-valued functions and the ordinary pointwise ring operations. Taking the
image in a filter germ keeps equality on one neighborhood. A base cutoff proves that
locally smooth representatives give the same ring, including for a noncompact fiber.
-/

open Filter Topology Set Function Metric
open scoped ContDiff

@[expose] public section

noncomputable section

namespace Submersion

variable (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Global functions with derivatives of every order. -/
def smoothRing : Subring (E → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := show ContDiff ℝ ∞ (fun _ : E ↦ (0 : ℝ)) from contDiff_const
  one_mem' := show ContDiff ℝ ∞ (fun _ : E ↦ (1 : ℝ)) from contDiff_const
  add_mem' := fun {f g} hf hg ↦
    (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ g from hg)
  neg_mem' := fun {f} hf ↦ (show ContDiff ℝ ∞ f from hf).neg
  mul_mem' := fun {f g} hf hg ↦
    (show ContDiff ℝ ∞ f from hf).mul (show ContDiff ℝ ∞ g from hg)

abbrev Smooth := ↥(smoothRing E)

variable {E F}

/-- Pullback by a smooth map. -/
def pull (p : F → E) (hp : ContDiff ℝ ∞ p) : Smooth E →+* Smooth F where
  toFun f := ⟨f.1 ∘ p, ContDiff.comp (show ContDiff ℝ ∞ f.1 from f.2) hp⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Smooth germs represented by global smooth functions. -/
def germRing (l : Filter E) : Subring (Germ l ℝ) :=
  ((Germ.coeRingHom l).comp (smoothRing E).subtype).range

abbrev SmoothGerm (l : Filter E) := ↥(germRing l)

/-- Passage to the germ. -/
def germ (l : Filter E) : Smooth E →+* SmoothGerm l :=
  ((Germ.coeRingHom l).comp (smoothRing E).subtype).rangeRestrict

theorem germ_surjective (l : Filter E) : Surjective (germ l) :=
  RingHom.rangeRestrict_surjective _

theorem germ_eq {l : Filter E} {f g : Smooth E} :
    germ l f = germ l g ↔ f.val =ᶠ[l] g.val :=
  Subtype.ext_iff.trans Germ.coe_eq

/-- Pullback of germs along a map taking one filter to the other. -/
def germPull {l : Filter E} {k : Filter F} (p : F → E) (hp : ContDiff ℝ ∞ p)
    (ht : Tendsto p k l) : SmoothGerm l →+* SmoothGerm k where
  toFun f := ⟨f.1.compTendsto p ht, by
    obtain ⟨g, rfl⟩ := germ_surjective l f
    exact ⟨pull p hp g, rfl⟩⟩
  map_one' := rfl
  map_mul' a b := by
    obtain ⟨a, rfl⟩ := germ_surjective l a
    obtain ⟨b, rfl⟩ := germ_surjective l b
    rfl
  map_zero' := rfl
  map_add' a b := by
    obtain ⟨a, rfl⟩ := germ_surjective l a
    obtain ⟨b, rfl⟩ := germ_surjective l b
    rfl

@[simp]
theorem germPull_germ {l : Filter E} {k : Filter F} (p : F → E) (hp : ContDiff ℝ ∞ p)
    (ht : Tendsto p k l) (f : Smooth E) :
    germPull p hp ht (germ l f) = germ k (pull p hp f) := rfl

variable (E F)

/-- Coordinate pullback on global rings. -/
def projection : Smooth E →+* Smooth (E × F) := pull Prod.fst contDiff_fst

/-- The point-germ pullback at the origin. -/
def pointProjection : SmoothGerm (𝓝 (0 : E)) →+* SmoothGerm (𝓝 (0 : E × F)) :=
  germPull Prod.fst contDiff_fst continuous_fst.continuousAt

/-- Shrinking only the base means equality on a neighborhood times the whole fiber. -/
def fiberFilter : Filter (E × F) := comap Prod.fst (𝓝 (0 : E))

/-- Whole-fiber germ pullback. -/
def fiberProjection : SmoothGerm (𝓝 (0 : E)) →+* SmoothGerm (fiberFilter E F) :=
  germPull Prod.fst contDiff_fst tendsto_comap

variable {E F}

/-- Every representative smooth over one base neighborhood has a globally smooth
representative on a smaller base neighborhood. Take `p = id` for ordinary point germs. -/
theorem extend_near [FiniteDimensional ℝ E] {s : Set E} {x : E} (hs : s ∈ 𝓝 x)
    {p : F → E} (hp : ContDiff ℝ ∞ p) {g : F → ℝ} (hg : ContDiffOn ℝ ∞ g (p ⁻¹' s)) :
    ∃ f : Smooth F, f.val =ᶠ[comap p (𝓝 x)] g := by
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hs
  let χ : ContDiffBump x :=
    ⟨ε / 2 / 2, ε / 2, half_pos (half_pos hε), half_lt_self (half_pos hε)⟩
  have h : ContDiff ℝ ∞ (fun y ↦ χ (p y) * g y) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : p y ∈ ball x ε
    · have hy' : p ⁻¹' s ∈ 𝓝 y :=
        hp.continuous.continuousAt.preimage_mem_nhds (mem_of_superset
          (isOpen_ball.mem_nhds hy) he)
      exact (χ.contDiff.comp hp).contDiffAt.mul (hg.contDiffAt hy')
    · have out : p y ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        exact fun hmem ↦ hy (closedBall_subset_ball (half_lt_self hε) hmem)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hp.continuous.continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp out)] with z hz
      exact mul_eq_zero_of_left hz _
  refine ⟨⟨fun y ↦ χ (p y) * g y, h⟩, ?_⟩
  filter_upwards [(show Tendsto p (comap p (𝓝 x)) (𝓝 x) from tendsto_comap).eventually
    χ.eventuallyEq_one] with z hz
  exact show χ (p z) * g z = g z by rw [hz, Pi.one_apply, one_mul]

end Submersion
