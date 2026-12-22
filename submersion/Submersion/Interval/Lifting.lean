module

public import Submersion.Interval.Compact
public import Submersion.Interval.Threshold

/-!
# One finite frame for an entire parameter family

Only the base is compressed. All Hilbert evaluations use the same carrier.
A frame of the smaller width on the entire base follows before zero padding.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace Submersion.Interval

variable {q : ℕ} {I : Set ℝ}

/-- Transfer the fixed-domain image theorem without losing any columns. -/
theorem ImageFactors.on_open (image : ImageFactors q) {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (op : IsOpen I) {X : ℝ → Rows H q} (s : ContDiffOn ℝ ∞ X I) :
    ∃ (C : ℝ → Mat q (width q)) (L : ℝ → Rows H (width q)), ImageFrame I X C L := by
  obtain ⟨G, w, sg, sw, pos, eq⟩ := compress_curve op s
  obtain ⟨C, L, h⟩ := image H G sg.contDiffOn
  have mem : MapsTo intoBox I factorDomain := fun x _ ↦ box_mem x
  refine ⟨C ∘ intoBox, w⁻¹ • (L ∘ intoBox), h.left.comp box_smooth.contDiffOn mem,
    (sw.contDiffOn.inv fun x hx ↦ (pos x hx).ne').smul (h.right.comp box_smooth.contDiffOn mem),
    ?_, ?_⟩
  · intro t ht v i
    have e := h.product _ (box_mem t) v i
    rw [eq t ht] at e
    change w t * X t i v = ∑ j, C (intoBox t) i j * L (intoBox t) j v at e
    change X t i v = ∑ j, C (intoBox t) i j * ((w t)⁻¹ * L (intoBox t) j v)
    simp_rw [mul_left_comm (C (intoBox t) i _) (w t)⁻¹, ← Finset.mul_sum]
    rw [← e, inv_mul_cancel_left₀ (pos t ht).ne']
  · intro t ht j
    obtain ⟨v, hv⟩ := h.image _ (box_mem t) j
    refine ⟨w t • v, fun i ↦ ?_⟩
    rw [Function.comp_apply, hv, eq t ht, map_smul]
    rfl

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {p : ℕ} {Y : Set P} {A : Fin p → Fin q → ℝ → ℝ} {B : Fin q → ℝ × P → ℝ}

/-- The coding lemma of the finite-relation section. -/
structure Code (I : Set ℝ) (Y : Set P) (A : Fin p → Fin q → ℝ → ℝ)
    (B : Fin q → ℝ × P → ℝ) where
  H : Type
  [norm : NormedAddCommGroup H]
  [inner : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  X : ℝ → Rows H q
  Γ : P → H
  smooth : ContDiffOn ℝ ∞ X I
  param : ContDiffOn ℝ ∞ Γ Y
  kernel : ∀ x ∈ I, ∀ v : H, ∀ i, ∑ j, A i j x * X x j v = 0
  recover : ∀ z ∈ I ×ˢ Y, ∀ j, B j z = X z.1 j (Γ z.2)

attribute [instance] Code.norm Code.inner Code.complete

/-- The input family and all the parameters are fixed before choosing the carrier. -/
def Coding (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] : Prop :=
  ∀ (I : Set ℝ) (Y : Set P), I.Nonempty → IsOpen I → OrdConnected I → IsOpen Y →
    ∀ {p q : ℕ} (A : Fin p → Fin q → ℝ → ℝ) (B : Fin q → ℝ × P → ℝ),
      Relation I Y A B → Nonempty (Code I Y A B)

theorem Code.evaluate (c : Code I Y A B) {n : ℕ} {C : ℝ → Mat q n} {L : ℝ → Rows c.H n}
    (h : ImageFrame I c.X C L) : Frame I Y A B n := by
  refine ⟨fun i j x ↦ C x i j, fun j z ↦ L z.1 j (c.Γ z.2), ?_, ?_, ?_, ?_⟩
  · exact fun i j ↦ contDiffOn_pi.mp (contDiffOn_pi.mp h.left i) j
  · intro j
    have s : ContDiffOn ℝ ∞ (L ∘ Prod.fst) (I ×ˢ Y) :=
      h.right.comp contDiffOn_fst fun _ hz ↦ hz.1
    have t : ContDiffOn ℝ ∞ (c.Γ ∘ Prod.snd) (I ×ˢ Y) :=
      c.param.comp contDiffOn_snd fun _ hz ↦ hz.2
    exact (contDiffOn_pi.mp s j).clm_apply t
  · intro x hx i j
    obtain ⟨v, hv⟩ := h.image x hx j
    simp_rw [hv]
    exact c.kernel x hx v i
  · intro z hz i
    exact (c.recover z hz i).trans (h.product _ hz.1 _ i)

theorem global_frames (image : ∀ d, ImageFactors d) (coding : Coding P) : GlobalFrames P := by
  intro I Y ne op co yo p q A B rel
  obtain ⟨c⟩ := coding I Y ne op co yo A B rel
  obtain ⟨_, _, h⟩ := (image q).on_open op c.smooth
  exact c.evaluate h

theorem relations_of_image (image : ∀ d, SmoothImageFactors d d) (coding : Coding P) :
    RelationLifting P :=
  (global_frames (fun d ↦ (image d).qualitative) coding).lifting

theorem flatness_of_image [FiniteDimensional ℝ P] (image : ∀ d, SmoothImageFactors d d)
    (coding : Coding P) : IntervalFlatness P :=
  interval_flatness_of_relations (relations_of_image image coding)

end Submersion.Interval
