module

public import Submersion.Interval.Decode
public import Submersion.Interval.Series

/-!
# Whole-parameter Hilbert coding

For each output row, each derivative and each closed rational interval in
the base, store one Sobolev block. A countable Hilbert sum gives one smooth
parameter map. Evaluating on the closed span recovers the full smooth family
and enforces the base relations before any image factorization is applied.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval

abbrev Window (I : Set ℝ) :=
  {s : ℚ × ℚ // (s.1 : ℝ) < s.2 ∧ Icc (s.1 : ℝ) s.2 ⊆ I}

variable {I : Set ℝ}

theorem window_at (op : IsOpen I) {x : ℝ} (hx : x ∈ I) :
    ∃ s : Window I, x ∈ Ioo (s.val.1 : ℝ) s.val.2 := by
  obtain ⟨u, v, ⟨l, r⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (op.mem_nhds hx)
  obtain ⟨a, ha, ax⟩ := exists_rat_btwn l
  obtain ⟨b, xb, hb⟩ := exists_rat_btwn r
  exact ⟨⟨(a,b), ax.trans xb, (Icc_subset_Ioo ha hb).trans sub⟩, ax, xb⟩

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {Y : Set P} {p q : ℕ} {A : Fin p → Fin q → ℝ → ℝ} {B : Fin q → ℝ × P → ℝ}

theorem encode [NeZero q] (ne : I.Nonempty) (op : IsOpen I) (yo : IsOpen Y)
    (rel : Relation I Y A B) : Nonempty (Code I Y A B) := by
  classical
  obtain ⟨x₀, hx₀⟩ := ne
  obtain ⟨s₀, _⟩ := window_at op hx₀
  have : Nonempty (Window I) := ⟨s₀⟩
  obtain ⟨e, onto⟩ := exists_surjective_nat (Fin q × ℕ × Window I)
  let a (n : ℕ) : ℝ := (e n).2.2.val.1
  let b (n : ℕ) : ℝ := (e n).2.2.val.2
  let E (n : ℕ) := Sobolev.Block (a n) (b n)
  have blocks (n) : ∃ g : P → E n, ContDiffOn ℝ ∞ g Y ∧
      ∀ x ∈ Icc (a n) (b n), ∀ y ∈ Y,
        Sobolev.evaluate (a n) (b n) x (g y) = baseJet (B (e n).1) (e n).2.1 (x,y) :=
    Sobolev.block op yo (smooth_baseJet op yo (rel.family _) _) (e n).2.2.property.1.le
      (e n).2.2.property.2
  choose g smooth eval using blocks
  obtain ⟨Γ, read, sg, recover⟩ := pack (E := E) yo smooth
  apply code_of_readable op yo rel sg
  intro i k x hx
  obtain ⟨s, hs⟩ := window_at op hx
  obtain ⟨n, en⟩ := onto (i,k,s)
  have mem : x ∈ Ioo (a n) (b n) := by simpa only [a, b, en] using hs
  obtain ⟨C, p, bound⟩ := Sobolev.uniform_bound (a n) (b n)
  refine ⟨C * ‖read n‖, mul_nonneg p (norm_nonneg _), ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds mem] with t ht
  let L := Sobolev.evaluate (a n) (b n) t
  refine ⟨L.comp (read n), (L.opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_right (bound t) (norm_nonneg _)), ?_⟩
  intro y hy
  rw [ContinuousLinearMap.comp_apply, recover n y hy]
  exact (eval n t (Ioo_subset_Icc_self ht) y hy).trans (by rw [en])

/-- The coding lemma on the entire original product. The construction also
works on disconnected open subsets of the real line. -/
theorem whole_parameter_coding : Coding P := by
  intro I Y ne op _ yo p q A B rel
  cases q with
  | zero =>
    exact ⟨{ H := ℝ
             X := fun _ ↦ 0
             Γ := fun _ ↦ 0
             smooth := contDiffOn_const
             param := contDiffOn_const
             kernel := by simp
             recover := fun _ _ i ↦ i.elim0 }⟩
  | succ q => exact encode ne op yo rel

/-- A global frame of width Wq from just the qualitative image input. -/
theorem frames_of_qualitative (image : ∀ d, ImageFactors d) : GlobalFrames P :=
  global_frames image whole_parameter_coding

theorem relations_of_smooth_factors (image : ∀ d, SmoothImageFactors d d) :
    RelationLifting P :=
  relations_of_image image whole_parameter_coding

/-- Theorems 1 and 2 from Theorem 3 with rank bound equal to output dimension. -/
theorem flatness_of_smooth_factors (image : ∀ d, SmoothImageFactors d d) :
    IntervalFlatness P :=
  flatness_of_image image whole_parameter_coding

theorem threshold_of_smooth_factors {m r : ℕ} (hr : 1 ≤ r)
    (image : ∀ d, SmoothImageFactors d d) :
    ((projection (Coord m) (Coord r)).Flat ↔ m ≤ 1) ∧
    ((pointProjection (Coord m) (Coord r)).Flat ↔ m ≤ 1) :=
  coordinate_threshold hr (relations_of_smooth_factors image)

end Submersion.Interval
