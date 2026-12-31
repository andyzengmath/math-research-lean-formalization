module

public import GlobalResolutions.UpperSamples
public import GlobalResolutions.UpperChange
public import GlobalResolutions.UpperTangent
public import GlobalResolutions.PauseJetScale

@[expose] public section

/-!
# The two lists of sample jets in a cut

Precomposing the derivative on the height face by the chart derivative
gives jets with disjoint sets of source variables. Each block uses its
own simplex face and its own projection from the product.
-/

open MeasureTheory GlobalResolutions.Kernel.Upper

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N m l r a b : ℕ}

/-- The jet of the upper sample in the unsplit domain. -/
def upperJet (j : Fin (m + 1)) (v : Times N × Times m) (i : Fin N) :
    TangentJet (Times N × Times m) (m + 1) :=
  (heightSample theta j 1 i v, fderiv ℝ (heightSample theta j 1 i) v)

/-- The front and back jets, in order, on the product domain. -/
def blockJets (w : (Times l × Times a) × (Times r × Times b)) :
    Fin (l + r) → TangentJet ((Times l × Times a) × (Times r × Times b)) (a + b + 1) :=
  Fin.append
    (fun i : Fin l =>
      ((frontFace a b).map (slotJet i w.1).1,
        (frontFace a b).linear.comp ((slotJet i w.1).2.comp (ContinuousLinearMap.fst ℝ _ _))))
    (fun i : Fin r =>
      ((backFace a b).map (slotJet i w.2).1,
        (backFace a b).linear.comp ((slotJet i w.2).2.comp (ContinuousLinearMap.snd ℝ _ _))))

theorem ae_chart_jets (l r a b : ℕ) :
    ∀ᵐ w ∂(measure l a).prod (measure r b),
      let t := upperJet (heightIndex a b) (chart l r a b (seam a b) w)
      (fun i => ((t i).1, (t i).2.comp (chartTangent l r a b (seam a b)))) = blockJets w := by
  have he := (quasiMeasurePreserving_chart l r a b (seam_mem a b)).ae
    (ae_heightSample (l + r) (heightIndex a b) 1)
  filter_upwards [he, ae_upper_germs l r a b,
    Measure.quasiMeasurePreserving_fst.ae (ae_slotPath l a),
    Measure.quasiMeasurePreserving_snd.ae (ae_slotPath r b)] with w hd hg hf hb
  have ht := hasFDerivAt_chart l r a b (seam a b) w
  dsimp only
  funext i
  cases i using Fin.addCases with
  | left i =>
    rw [blockJets, Fin.append_left]
    refine Prod.ext (hg.1 i).eq_of_nhds ?_
    have h := (hf i).2.1.hasFDerivAt.comp w hasFDerivAt_fst
    exact ((hd (i.castAdd r)).hasFDerivAt.comp w ht).unique
      ((((frontFace a b).hasFDerivAt _).comp w h).congr_of_eventuallyEq (hg.1 i))
  | right i =>
    rw [blockJets, Fin.append_right]
    refine Prod.ext (hg.2 i).eq_of_nhds ?_
    have h := (hb i).2.1.hasFDerivAt.comp w hasFDerivAt_snd
    exact ((hd (i.natAdd l)).hasFDerivAt.comp w ht).unique
      ((((backFace a b).hasFDerivAt _).comp w h).congr_of_eventuallyEq (hg.2 i))

end GlobalResolutions.Kernel.TimeShuffle.Raw
