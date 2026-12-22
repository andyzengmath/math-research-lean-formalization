module

public import Submersion.Interval.Local.Transport
public import Submersion.Interval.Local.FiniteType

/-!
# From the smooth block estimate to division and rational blocks

Both full operator factors are divided with a loss of k derivatives.
Only the remainders and the smooth lower block enter the rational
problem. That lower block is controlled without dividing by h.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Horner form of a vector-valued polynomial of degree strictly below k. -/
inductive Below : ℕ → (ℝ → V) → Prop
  | zero : Below 0 (fun _ ↦ 0)
  | succ {k : ℕ} {g : ℝ → V} (c : V) (lower : Below k g) :
      Below (k+1) (fun x ↦ c + x • g x)

/-- The estimate needed from finite-order monic division. -/
def MonicDivision : Prop :=
  ∀ (a : ℝ), a ∈ Ioo (0:ℝ) (1/4) → ∀ k m : ℕ, ∀ B : ℝ, 0 ≤ B →
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (h : ℝ → ℝ) (f : ℝ → V), Split a k h → Bound (box (2*a)) (m+k) f B →
      ∃ q r, Bound (box (2*a)) m q K ∧ Bound (box (2*a)) m r K ∧ Below k r ∧
        ∀ t ∈ box (2*a), f t = h t • q t + r t

/-- The rational input in block form. The top and left off-diagonal
blocks are polynomials of degree less than k. The single equation on W
fixes it on the dense complement of the real roots. -/
def RationalBlocks (d p : ℕ) : Prop :=
  ∀ (k m : ℕ) (a : ℝ), a ∈ Ioo (0:ℝ) (1/4) →
    ∃ s : ℕ, ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (h : ℝ → ℝ) (Z : ℝ → Mat d p) (Y : ℝ → Rows H p) (W : ℝ → Rows H d),
      Split a k h → Below k Z → Below k Y →
      Bound (box (2*a)) s h B → Bound (box (2*a)) s Z B →
      Bound (box (2*a)) s Y B → Bound (box (2*a)) s W B →
      (∀ t ∈ box (2*a), Compatible (h t) (Z t) (Y t) (W t)) →
      ∃ (A : ℝ → Mat p p) (C : ℝ → Mat d p) (G : ℝ → Mat p p) (L : ℝ → Rows H p),
        Bound (box a) m A K ∧ Bound (box a) m C K ∧
        Bound (box a) m G K ∧ Bound (box a) m L K ∧
        ∀ t ∈ box a, BlockFrame (h t) (Z t) (Y t) (W t) (A t) (C t) (G t) (L t)

theorem block_step (divide : MonicDivision) {d p : ℕ} (rat : RationalBlocks d p) :
    BlockStep d p := by
  intro k m a ha
  obtain ⟨l, use⟩ := rat k m a ha
  let s := max m l
  have ls : l ≤ s := le_max_right _ _
  have ms : m ≤ s := le_max_left _ _
  refine ⟨s+k, fun B b ↦ ?_⟩
  obtain ⟨J, j, div⟩ := divide a ha k s B b
  let T := B + productCost s p B J + productCost s p J J
  let E := max T (max B J)
  have be : B ≤ E := (le_max_left _ _).trans (le_max_right _ _)
  have je : J ≤ E := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨K, pos, solve⟩ := use E (b.trans be)
  let U := K + productCost m p J K
  let R := productCost m p K J + K
  have ku : K ≤ U := le_add_of_nonneg_right (by unfold productCost; positivity)
  refine ⟨max U R, pos.trans (ku.trans (le_max_left _ _)), ?_⟩
  intro H _ _ _ h Z Y W split bh bz bys bw com
  obtain ⟨P, Z₀, bp, bz₀, lz, z⟩ := div _ h Z split bz
  obtain ⟨Q, Y₀, bq, by₀, ly, y⟩ := div _ h Y split bys
  let W₀ (t) := remainder (W t) (Z t) (P t) (Q t) (Y₀ t)
  have rem : Bound (box (2*a)) s W₀ T :=
    ((bw.lower (Nat.le_add_right s k)).sub
      ((bz.lower (Nat.le_add_right s k)).mix_bound bq)).sub (bp.mix_bound by₀)
  obtain ⟨A, C, G, L, ba, bc, bg, bl, fr⟩ := solve H h Z₀ Y₀ W₀ split lz ly
    ((bh.lower (ls.trans (Nat.le_add_right s k))).weaken be)
    ((bz₀.lower ls).weaken je) ((by₀.lower ls).weaken je)
    ((rem.lower ls).weaken (le_max_left _ _))
    (fun t ht ↦ compatible_remainder (z t ht) (y t ht) (com t ht))
  have sub : box a ⊆ box (2*a) := box_mono (by linarith [ha.1])
  have left := bc.add (((bp.lower ms).restrict sub).mix_bound ba)
  have right := (bg.mix_bound ((bq.lower ms).restrict sub)).add bl
  exact ⟨A, _, _, ba.weaken (ku.trans (le_max_left _ _)), left.weaken (le_max_left _ _),
    right.weaken (le_max_right _ _),
    fun t ht ↦ transport (z t (sub ht)) (y t (sub ht)) (fr t ht)⟩

theorem finite_type_step (prepare : ScalarPreparation) (divide : MonicDivision)
    (rational : ∀ d r, r ≤ d → RationalBlocks d (width r + 1)) : FiniteTypeStep :=
  local_induction prepare fun d r le ↦ block_step divide (rational d r le)

theorem smooth_image (prepare : ScalarPreparation) (divide : MonicDivision)
    (rational : ∀ d r, r ≤ d → RationalBlocks d (width r + 1))
    (family : FiniteOrderStep) (d r : ℕ) (le : r ≤ d) : SmoothImageFactors d r :=
  image_induction (finite_type_step prepare divide rational) family d r le

end Submersion.Interval.Local
