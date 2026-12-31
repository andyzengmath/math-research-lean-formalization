module

public import GlobalResolutions.OrderedVolume

@[expose] public section

/-!
# Joining two time and height tuples

The two time blocks come first, followed by the two height blocks.
This reordering preserves product volume, including empty blocks.
-/

open MeasureTheory

noncomputable section

namespace GlobalResolutions.Kernel.Upper

/-- Concatenate two coordinate tuples as a measurable equivalence. -/
def appendCoords (l r : ℕ) : Times l × Times r ≃ᵐ Times (l + r) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin l ⊕ Fin r => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv)

private theorem appendCoords_apply {l r : ℕ} (x : Times l) (y : Times r) :
    appendCoords l r (x, y) = Fin.append x y := by
  funext i
  cases i using Fin.addCases with
  | left k =>
    rw [Fin.append_left]
    exact Equiv.piCongrLeft_sumInl (fun _ => ℝ) finSumFinEquiv x y k
  | right k =>
    rw [Fin.append_right]
    exact Equiv.piCongrLeft_sumInr (fun _ => ℝ) finSumFinEquiv x y k

private theorem measurePreserving_appendCoords (l r : ℕ) :
    MeasurePreserving (appendCoords l r) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin l ⊕ Fin r => ℝ)).trans
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) finSumFinEquiv)

/-- Put the times of both factors before the heights of both factors. -/
def join (l r a b : ℕ) :
    (Times l × Times a) × (Times r × Times b) ≃ᵐ Times (l + r) × Times (a + b) :=
  let swap : Times a × Times r × Times b ≃ᵐ Times r × Times a × Times b :=
    MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl (Times b))).trans
        MeasurableEquiv.prodAssoc)
  let regroup := MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl (Times l)).prodCongr swap).trans MeasurableEquiv.prodAssoc.symm)
  regroup.trans ((appendCoords l r).prodCongr (appendCoords a b))

theorem join_apply {l r a b : ℕ} (v : (Times l × Times a) × (Times r × Times b)) :
    join l r a b v = (Fin.append v.1.1 v.2.1, Fin.append v.1.2 v.2.2) :=
  Prod.ext (appendCoords_apply v.1.1 v.2.1) (appendCoords_apply v.1.2 v.2.2)

theorem measurePreserving_join (l r a b : ℕ) : MeasurePreserving (join l r a b) volume volume := by
  have hc : MeasurePreserving (MeasurableEquiv.prodComm : Times a × Times r ≃ᵐ Times r × Times a)
      volume volume := Measure.measurePreserving_swap
  have h : MeasurePreserving (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl (Times b)) :
      (Times a × Times r) × Times b ≃ᵐ (Times r × Times a) × Times b) volume volume :=
    hc.prod (MeasurePreserving.id volume)
  have hs := (MeasurePreserving.symm _ volume_preserving_prodAssoc).trans
    (h.trans volume_preserving_prodAssoc)
  dsimp only [join]
  refine MeasurePreserving.trans (μb := volume) ?_ ?_
  · exact volume_preserving_prodAssoc.trans
      (((MeasurePreserving.id (volume : Measure (Times l))).prod hs).trans
        (MeasurePreserving.symm _ volume_preserving_prodAssoc))
  · exact (measurePreserving_appendCoords l r).prod (measurePreserving_appendCoords a b)

theorem setIntegral_join {l r a b : ℕ} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : Times (l + r) × Times (a + b) → A) (s : Set ((Times l × Times a) × (Times r × Times b))) :
    (∫ y in join l r a b '' s, f y) = ∫ x in s, f (join l r a b x) :=
  (measurePreserving_join l r a b).setIntegral_image_emb (join l r a b).measurableEmbedding f s

end GlobalResolutions.Kernel.Upper
