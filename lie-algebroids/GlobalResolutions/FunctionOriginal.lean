module

public import GlobalResolutions.FunctionEndpoint
public import GlobalResolutions.FunctionInput
public import GlobalResolutions.FunctionCuts
public import GlobalResolutions.BarRearrange

@[expose] public section

/-!
# The original word at a function slot

The degree equation fixes the length and total degree of the retained
list at the first endpoint. In higher dimension the supported word has
at least two letters.
-/

open MeasureTheory
open GlobalResolutions.Kernel.Twist GlobalResolutions.Kernel.TimeShuffle

noncomputable section

namespace GlobalResolutions.Kernel.Bar.FunctionWord

variable {d k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Input k → Forms E A (d + 1))
    (j : Counts k) (a : Fin (blocks j).length → Fin (d + 2)) (i : Fin (blocks j).length)
    (hi : a i = 0) (hc : Contributing (p := d + 1) ⟨j, a⟩)

include hi hc

private theorem length_gt_one (hd : 0 < d) : 1 < (blocks j).length := by
  by_contra! h
  have := i.isLt
  have hzero : ∑ b, (a b).val = 0 := Finset.sum_eq_zero fun b _ => by
    have hb : b = i := Fin.ext (by omega)
    rw [hb, hi]
    rfl
  have he : (∑ b, (a b).val) + 2 = (blocks j).length + (d + 1) := hc.2.1
  omega

private theorem start_degree (h : i.val = 0) :
    let r := (letters m f j a).drop (i.val + 1)
    ord (degrees r) = r.length + d := by
  let w := letters m f j a
  have hs : ord (degrees w) = ∑ b, (a b).val := by
    unfold w letters
    rw [degrees_ofFn]
    exact ord_ofFn (slotDegree j m) (fun b => (a b).val)
  have he : (∑ b, (a b).val) + 2 = (blocks j).length + (d + 1) := hc.2.1
  have hw : w.length = (blocks j).length := List.length_ofFn
  have hw' : w = (slotDegree j m i, 0, f (input j i)) :: w.drop (i.val + 1) := by
    have e := List.cons_getElem_drop_succ (l := w) (n := i.val) (h := by omega)
    rw [show w[i.val]'(by omega) = (slotDegree j m i, 0, f (input j i)) by
      simp only [w, letters, List.getElem_ofFn, hi], h, List.drop_zero] at e
    rw [h]
    exact e.symm
  rw [hw'] at hs
  simp only [degrees, ord, List.map_cons, Fin.val_zero, List.sum_cons, zero_add] at hs
  change ord (degrees (w.drop (i.val + 1))) = (w.drop (i.val + 1)).length + d
  rw [List.length_drop]
  unfold ord degrees
  omega

theorem supported_function_word [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace A]
    {P : Set E} {x : E} (hf : ∀ b, SmoothForms P (f b)) (hx : x ∈ P) (hd : 0 < d) :
    outputWord m f ⟨j, a⟩ x = inputWord m f ⟨j, a⟩ x := by
  have hn := length_gt_one j a i hi hc hd
  rw [outputWord_function suspended expanded_suspended m f j a i hd hn hi x,
    inputWord_function suspended expanded_suspended m f j a i hi x]
  let w := letters m f j a
  let l := w.take i.val
  let r := w.drop (i.val + 1)
  have hw : w.length = (blocks j).length := List.length_ofFn
  have hl : l.length = i.val := List.length_take.trans (min_eq_left (by omega))
  have hr : r.length = 0 ↔ i.val + 1 = (blocks j).length := by
    rw [show r = w.drop (i.val + 1) from rfl, List.length_drop]
    omega
  have hreg : regular P w := by
    intro b hb
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hb
    exact hf (input j c)
  have hs : regular P (l ++ r) := by
    intro b hb
    exact hreg _ ((List.mem_append.mp hb).elim List.mem_of_mem_take List.mem_of_mem_drop)
  have hdeg : l = [] → ord (degrees r) = r.length + d := fun h =>
    start_degree m f j a i hi hc (by rw [← hl, h]; rfl)
  have hp : l.length = 0 → prefixDegree m j i.val = 0 := by
    intro h
    rw [hl] at h
    simp [h, prefixDegree]
  have h := marked_products l r (inputDegree m (input j i)) (f (input j i))
    (hf _) hs hx hdeg (bare m) (prefixDegree m j i.val) hp
  simpa only [hl, hr] using h.symm

end GlobalResolutions.Kernel.Bar.FunctionWord
