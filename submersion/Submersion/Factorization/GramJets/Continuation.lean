module

public import Submersion.Factorization.GramJets.Overlap

/-!
# Extending a prescribed Gram factor germ along a closed interval

A chart carries any germ across each short segment. Connectedness
propagates existence to the endpoint. Applying this on each side and
matching on the original germ preserves all prescribed center derivatives.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.GramJets

open Submersion.Interval Interval.Fractions

variable {p n k : ℕ} {G : ℝ → Mat p p} {F : ℝ → Mat p n}
  {x y : ℝ} {U : Set (Mat p p)} {T : Corrector p n}

def Reach (G : ℝ → Mat p p) (F : ℝ → Mat p n) (y : ℝ) :=
  ∃ Q, Q =ᶠ[𝓝 0] F ∧ ∀ t ∈ Icc 0 y, Around G Q t

theorem Reach.left (h : Reach G F y) (le : x ≤ y) : Reach G F x := by
  obtain ⟨Q, e, l⟩ := h
  exact ⟨Q, e, fun t ht ↦ l t ⟨ht.1, ht.2.trans le⟩⟩

theorem Reach.next (h : Reach G F x) (start : 0 ≤ x) (le : x ≤ y) (c : Chart k U T)
    (cover : ∀ t ∈ Icc x y, ∀ᶠ u in 𝓝 t, Stable G k u ∧ G u ∈ U) :
    Reach G F y := by
  obtain ⟨Q, e, l⟩ := h
  obtain ⟨R, eq, good⟩ := on_chart c (cover _ (left_mem_Icc.mpr le))
    (l _ (right_mem_Icc.mpr start))
  refine ⟨splice x Q R, (splice_left eq.symm start).trans e, fun t ht ↦ ?_⟩
  rcases le_total t x with b | b
  · exact (l t ⟨ht.1, b⟩).congr (splice_left eq.symm b)
  have v : Around G R t := (cover t ⟨b, ht.2⟩).mono fun _ w ↦ good _ w.1 w.2
  exact v.congr (splice_right eq.symm b)

theorem reach_right (s : ∀ t ∈ Icc (0:ℝ) 1, ∀ᶠ u in 𝓝 t, Stable G k u)
    (seed : Around G F 0) : Reach G F 1 := by
  let P (x y) := Reach G F x ↔ Reach G F y
  have loc (x) (hx : x ∈ Icc (0:ℝ) 1) : ∀ᶠ y in 𝓝[Icc (0:ℝ) 1] x, P x y := by
    have h := (s x hx).self_of_nhds
    obtain ⟨V, v, T, chart⟩ := correction n h.2.1 h.2.2
    have near : ∀ᶠ u in 𝓝 x, Stable G k u ∧ G u ∈ V := (s x hx).and (h.1.continuousAt v)
    obtain ⟨l, r, inx, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
    have ok (a b) (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r) (le : a ≤ b) (pa : 0 ≤ a) :
        Reach G F a ↔ Reach G F b := by
      refine ⟨fun e ↦ e.next pa le chart ?_, fun e ↦ e.left le⟩
      intro t ht
      have ht' := ordConnected_Ioo.out ha hb ht
      exact (isOpen_Ioo.eventually_mem ht').mono fun _ hu ↦ sub hu
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioo.eventually_mem inx)] with y hy iny
    rcases le_total x y with le | le
    · exact ok x y inx iny le hx.1
    exact (ok y x iny inx le hy.1).symm
  have fromZero := isPreconnected_Icc.induction₂ P loc
    (fun _ _ _ _ _ _ u v ↦ Iff.trans u v) (fun _ _ _ _ u ↦ Iff.symm u)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  exact fromZero.mp ⟨F, EventuallyEq.rfl, fun t ht ↦ (ht.2.antisymm ht.1).symm ▸ seed⟩

def reverse {V : Type} (f : ℝ → V) := fun t : ℝ ↦ f (-t)

theorem Around.reverse (h : Around G F x) :
    Around (GramJets.reverse G) (GramJets.reverse F) (-x) := by
  have ne : Tendsto (fun t : ℝ ↦ -t) (𝓝 (-x)) (𝓝 x) := by
    have l : Tendsto (fun t : ℝ ↦ -t) (𝓝 (-x)) (𝓝 (- -x)) := continuousAt_id.neg
    rwa [neg_neg] at l
  filter_upwards [ne.eventually h] with t ht
  exact ⟨ht.1.comp t contDiffAt_id.neg, ht.2⟩

theorem continuation (s : ∀ t ∈ window 1, ∀ᶠ u in 𝓝 t, Stable G k u)
    (seed : Around G F 0) :
    ∃ Q, Q =ᶠ[𝓝 0] F ∧ ∀ t ∈ window 1, Around G Q t := by
  obtain ⟨R, er, hr⟩ := reach_right (k := k)
    (fun t ht ↦ s t ⟨by linarith [ht.1], ht.2⟩) seed
  have neg (x) : Tendsto (fun t : ℝ ↦ -t) (𝓝 x) (𝓝 (-x)) := continuousAt_id.neg
  have ss (x) (hx : x ∈ Icc (0:ℝ) 1) : ∀ᶠ y in 𝓝 x, Stable (reverse G) k y := by
    have l := s (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    filter_upwards [(neg x).eventually l] with y hy
    exact ⟨hy.1.comp y contDiffAt_id.neg, hy.2⟩
  obtain ⟨L, el, hl⟩ := reach_right ss (F := reverse F) (by simpa using seed.reverse)
  have re : reverse L =ᶠ[𝓝 0] F := by
    have a := neg 0
    rw [neg_zero] at a
    filter_upwards [a.eventually el] with t ht
    simpa [reverse] using ht
  have eq := re.trans er.symm
  refine ⟨splice 0 (reverse L) R, (splice_right eq le_rfl).trans er, fun t ht ↦ ?_⟩
  rcases le_total t 0 with l | r
  · have h := (hl (-t) ⟨neg_nonneg.mpr l, by linarith [ht.1]⟩).reverse
    have e : reverse (reverse G) = G := by funext u; simp [reverse]
    rw [e, neg_neg] at h
    have ok : Around G (reverse L) t := h
    exact ok.congr (splice_left eq l)
  exact (hr t ⟨r, ht.2⟩).congr (splice_right eq r)

end Submersion.Factorization.GramJets
