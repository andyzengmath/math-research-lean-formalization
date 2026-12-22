module

public import GlobalResolutions.AffineTwoForm
public import GlobalResolutions.AffineExtensions

@[expose] public section

/-!
# Radial contraction of a two-form

Integrating the contracted two-form with its linear weight gives a one-form.
The integral varies smoothly in the endpoints and parameters, and vanishes
on every tangent to a segment from its center.
-/

open Set MeasureTheory
open scoped ContDiff
open GlobalResolutions.Kernel.Bar

noncomputable section

namespace GlobalResolutions.Affine

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def twoDensity (o : V) (β : TwoForm V) (z : V) (s : ℝ) : V →L[ℝ] ℝ :=
  s • twoSlots (β (o + s • (z - o))) (z - o)

def radialTwo (o : V) (β : TwoForm V) : OneForm V :=
  fun z => ∫ s in (0 : ℝ)..1, twoDensity o β z s

variable {o : V} {β : TwoForm V} {S : Set V}

theorem twoSlots_contDiff : ContDiff ℝ ∞ (twoSlots (V := V)) :=
  ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := V [⋀^Fin 2]→L[ℝ] ℝ)
    (F := V →L[ℝ] V →L[ℝ] ℝ) (n := ∞) (twoSlots (V := V))

theorem twoSlots_deriv (b : V [⋀^Fin 2]→L[ℝ] ℝ) :
    HasFDerivAt twoSlots twoSlots b :=
  ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := V [⋀^Fin 2]→L[ℝ] ℝ)
    (F := V →L[ℝ] V →L[ℝ] ℝ) (twoSlots (V := V))

/-- The same compact interval works on a neighborhood of every parameter
and endpoint in the original convex domain. -/
theorem radialTwo_extends {P : Set E} {B : E × V → V [⋀^Fin 2]→L[ℝ] ℝ}
    (cv : Convex ℝ S) (hB : Extends (P ×ˢ S) B) (ho : o ∈ S) :
    Extends (P ×ˢ S) (fun z : E × V => radialTwo o (B.curry z.1) z.2) := by
  obtain ⟨U, g, hU, hin, hg, he⟩ := hB
  let path := fun p : (E × V) × ℝ => (p.1.1, o + p.2 • (p.1.2 - o))
  let W := {z | ∀ s ∈ Icc (0 : ℝ) 1, path (z, s) ∈ U}
  have hp : ContDiff ℝ ∞ path := by unfold path; fun_prop
  have hW : IsOpen W := open_tube hp.continuous hU
  have inc : P ×ˢ S ⊆ W := fun _ hz _ hs => hin ⟨hz.1, cv.add_smul_sub_mem ho hz.2 hs⟩
  let G := fun (z : E × V) => twoDensity o (g.curry z.1) z.2
  have maps : MapsTo path (W ×ˢ Icc 0 1) U := fun p h => h.1 p.2 h.2
  have hc := twoSlots_contDiff.comp_contDiffOn (hg.comp hp.contDiffOn maps)
  have hv := hc.clm_apply (contDiffOn_fst.snd.sub (contDiffOn_const (c := o)))
  have hG : ContDiffOn ℝ ∞ G.uncurry (W ×ˢ Icc 0 1) := contDiffOn_snd.smul hv
  refine ⟨W, fun z => radialTwo o (g.curry z.1) z.2, hW, inc, ?_, ?_⟩
  · simp only [radialTwo, intervalIntegral.integral_of_le zero_le_one]
    exact hG.parametric_integral hW isCompact_Icc Ioc_subset_Icc_self measure_Ioc_lt_top.ne
  · intro z hz
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    exact congrArg (fun b => s • twoSlots b (z.2 - o))
      (he ⟨hz.1, cv.add_smul_sub_mem ho hz.2 hs⟩)

theorem radialTwo_congr {γ : TwoForm V} (cv : Convex ℝ S) (ho : o ∈ S)
    (he : EqOn β γ S) : EqOn (radialTwo o β) (radialTwo o γ) S := by
  intro z hz
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  exact congrArg (fun b => s • twoSlots b (z - o)) (he (cv.add_smul_sub_mem ho hz hs))

/-- The primitive annihilates the actual velocity of each root segment,
including the degenerate segment and both endpoints. -/
theorem radialTwo_edge (cv : Convex ℝ S) (ho : o ∈ S) (hβ : ContinuousOn β S)
    {p : V} (hp : p ∈ S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    radialTwo o β (o + t • (p - o)) (p - o) = 0 := by
  let z := o + t • (p - o)
  have hz : z ∈ S := cv.add_smul_sub_mem ho hp ht
  have hc : ContinuousOn (twoDensity o β z) (Icc 0 1) := by
    have path : Continuous (fun s : ℝ => o + s • (z - o)) := by fun_prop
    have hb := hβ.comp path.continuousOn (fun _ hs => cv.add_smul_sub_mem ho hz hs)
    exact continuousOn_id.smul ((twoSlots.continuous.comp_continuousOn hb).clm_apply
      (continuousOn_const (c := z - o)))
  have hi : IntervalIntegrable (twoDensity o β z) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hc
  change (∫ s in (0 : ℝ)..1, twoDensity o β z s) (p - o) = 0
  rw [ContinuousLinearMap.intervalIntegral_apply hi]
  simp [twoDensity, z, twoSlots_diag, -map_sub]

end GlobalResolutions.Affine