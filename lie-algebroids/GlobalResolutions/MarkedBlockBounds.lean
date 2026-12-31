module

public import GlobalResolutions.MarkedBlocks
public import GlobalResolutions.MarkedJet

@[expose] public section

/-!
# Bounds on the factors beside a marked time

The pair of retained products is smooth on a finite product of compact
jet domains at each parameter. Both products use the same sampled jets.
-/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] {n d : ℕ} {P : Set E}

private theorem contDiffOn_cut {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Set V} (v : Fin n → V → A) (hv : ∀ j, ContDiffOn ℝ ∞ (v j) W) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun y => ((List.ofFn fun j => v j y).take k).prod) W ∧
    ContDiffOn ℝ ∞ (fun y => ((List.ofFn fun j => v j y).drop k).prod) W := by
  induction n generalizing k with
  | zero =>
    simp only [List.ofFn_zero]
    exact ⟨contDiffOn_const, contDiffOn_const⟩
  | succ n ih =>
    cases k with
    | zero =>
      simp only [List.take_zero, List.drop_zero]
      exact ⟨contDiffOn_const, contDiffOn_orderedProduct hv⟩
    | succ k =>
      obtain ⟨hl, hr⟩ := ih (k := k) (fun j => v j.succ) (fun j => hv j.succ)
      simp only [List.ofFn_succ, List.take_succ_cons, List.prod_cons, List.drop_succ_cons]
      exact ⟨(hv 0).mul hl, hr⟩

/-- One bound covers both sides, including an empty prefix or suffix. -/
theorem marked_bounds {q : Fin (n + 1) → ℕ} (f : ∀ j, Coefficient E A d (q j))
    (e : Assignment q d) (i : Fin (n + 1)) {x : E}
    (hf : ∀ j : Fin n, Bar.SmoothForm P (f (i.succAbove j))) (hx : x ∈ P) :
    AEStronglyMeasurable (beforeMark f e i x) (measure n d) ∧
    AEStronglyMeasurable (afterMark f e i x) (measure n d) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ tz ∂measure n d,
      ‖beforeMark f e i x tz‖ ≤ C ∧ ‖afterMark f e i x tz‖ ≤ C := by
  let K : Set (Fin n → PathJet d) := univ.pi fun _ => jetDomain d
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_jetDomain d
  let z (tz : Times n × Times d) (j : Fin n) := (pathSamples d).atSlot j tz
  have hm : AEStronglyMeasurable z (measure n d) := by
    apply AEMeasurable.aestronglyMeasurable
    exact AEMeasurable.of_eval fun j => ((pathSamples d).measurable j).aemeasurable
  have hz : ∀ᵐ tz ∂measure n d, z tz ∈ K :=
    (ae_all_iff.mpr fun j : Fin n => (pathSamples d).mem j).mono fun _ h j _ => h j
  let F (j : Fin n) (y : E × (Fin n → PathJet d)) : A :=
    let k := i.succAbove j
    f k (y.1, (y.2 j).1) (fun a => (y.2 j).2 (sampleTime d k (direction (e ⟨k, a⟩))))
  have hF (j : Fin n) : ContDiffOn ℝ ∞ (F j) (P ×ˢ K) := by
    let k := i.succAbove j
    let u : Fin (q k) → ℝ × Times d := fun a => sampleTime d k (direction (e ⟨k, a⟩))
    have hproj := contDiff_apply ℝ (n := ∞) (fun _ : Fin n => PathJet d) j
    exact ((hf j).contDiffOn_jet u).comp
      (contDiffOn_fst.prodMk (hproj.comp_contDiffOn contDiffOn_snd))
      (fun _ hy => ⟨hy.1, hy.2 j (mem_univ _)⟩)
  let G (y : E × (Fin n → PathJet d)) : A × A :=
    (((List.ofFn fun j => F j y).take i.val).prod,
     ((List.ofFn fun j => F j y).drop i.val).prod)
  obtain ⟨hl, hr⟩ := contDiffOn_cut F hF i.val
  have hG : ContDiffOn ℝ ∞ G (P ×ˢ K) := hl.prodMk hr
  obtain ⟨hmeas, C, hC, hb⟩ := Bar.bounds_of_compact_samples hK hG hx hm hz
  refine ⟨hmeas.fst, hmeas.snd, C, hC, hb.mono ?_⟩
  intro tz h
  rw [Prod.norm_def] at h
  exact max_le_iff.mp h

end GlobalResolutions.Kernel.TimeShuffle.Raw
