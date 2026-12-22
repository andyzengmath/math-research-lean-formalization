module

public import Submersion.Factorization.Interpolation
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Positive rank-one curves in a real Hilbert space

We use bounded operators. For the input, a continuous linear inclusion
of a space of operators transports regularity and rapid decay. For the
output we work directly with the two columns.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff InnerProductSpace

namespace Submersion.Factorization

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A simultaneous two-column Gram identity on the entire interval. -/
def Gram (I : Set ℝ) (G : ℝ → H →L[ℝ] H) (a b : ℝ → H) : Prop :=
  ∀ t ∈ I, ∀ y, G t y = ⟪a t, y⟫_ℝ • a t + ⟪b t, y⟫_ℝ • b t

/-- Positive rank one is presented by pointwise outer products. There is
no assumed continuous choice of unit eigenvector. -/
structure PositiveCurve (I : Set ℝ) (G : ℝ → H →L[ℝ] H) : Prop where
  interval : OrdConnected I
  op : IsOpen I
  mem : 0 ∈ I
  regular : ContDiffOn ℝ 6 G I
  smooth : ContDiffOn ℝ ∞ G (I \ {0})
  rapid : Rapid G
  rank : ∀ t ∈ I \ {0}, ∃ w : H, w ≠ 0 ∧ ∀ y, G t y = ⟪w, y⟫_ℝ • w

def GramColumns (I : Set ℝ) (G : ℝ → H →L[ℝ] H) : Prop :=
  ∃ a b : ℝ → H, SecondJet I a ∧ SecondJet I b ∧ Gram I G a b

/-- Operator-norm formulation of the two-column target of Theorem III. -/
def PositiveSplitting (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : Prop :=
  ∀ I (G : ℝ → H →L[ℝ] H), PositiveCurve I G → GramColumns I G

/-- The outstanding construction before extension to the origin. Values at
zero can be assigned zero in the Gram identity. The estimates only concern
the second derivatives away from zero. -/
def PuncturedGram (I : Set ℝ) (G : ℝ → H →L[ℝ] H) : Prop :=
  ∃ a b : ℝ → H, ContDiffOn ℝ ∞ a (I \ {0}) ∧ ContDiffOn ℝ ∞ b (I \ {0}) ∧
    Acceleration a ∧ Acceleration b ∧ Gram I G a b

variable {I : Set ℝ} {G : ℝ → H →L[ℝ] H} {a b : ℝ → H}

theorem Gram.swap (h : Gram I G a b) : Gram I G b a :=
  fun t ht y ↦ (h t ht y).trans (add_comm _ _)

theorem Gram.bound (h : Gram I G a b) {t : ℝ} (ht : t ∈ I) :
    ‖a t‖ ^ 2 ≤ ‖G t‖ := by
  by_cases z : a t = 0
  · simp [z]
  have est := (real_inner_le_norm (G t (a t)) (a t)).trans
    (mul_le_mul_of_nonneg_right ((G t).le_opNorm _) (norm_nonneg _))
  rw [h t ht, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at est
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr z) 2)
  nlinarith only [est, sq_nonneg ⟪b t, a t⟫_ℝ]

theorem Gram.rapid (h : Gram I G a b) (op : IsOpen I) (h0 : 0 ∈ I) (hg : Rapid G) :
    Rapid a := by
  intro n
  filter_upwards [op.eventually_mem h0, hg (n*2)] with t ht hb
  have le := (h.bound ht).trans hb
  rw [pow_mul] at le
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp le

/-- The rapid value and velocity estimates and the C² extension follow from
one pair of smooth punctured columns with the acceleration bound. -/
theorem gram_of_acceleration (op : IsOpen I) (h0 : 0 ∈ I) (hg : Rapid G)
    (data : PuncturedGram I G) : GramColumns I G := by
  obtain ⟨a, b, sa, sb, da, db, eq⟩ := data
  exact ⟨a, b, second_jet op h0 sa (eq.rapid op h0 hg) da,
    second_jet op h0 sb (eq.swap.rapid op h0 hg) db, eq⟩

theorem positive_of_acceleration
    (lift : ∀ I (G : ℝ → H →L[ℝ] H), PositiveCurve I G → PuncturedGram I G) :
    PositiveSplitting H :=
  fun I G h ↦ gram_of_acceleration h.op h.mem h.rapid (lift I G h)

/-- Allows the input to be a curve in an operator space with a stronger norm,
via its continuous linear inclusion into bounded operators. -/
theorem PositiveCurve.of_inclusion {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (incl : S →L[ℝ] (H →L[ℝ] H)) {g : ℝ → S} (interval : OrdConnected I)
    (op : IsOpen I) (h0 : 0 ∈ I) (reg : ContDiffOn ℝ 6 g I)
    (smooth : ContDiffOn ℝ ∞ g (I \ {0})) (rapid : Rapid g)
    (rank : ∀ t ∈ I \ {0}, ∃ w : H, w ≠ 0 ∧ ∀ y, incl (g t) y = ⟪w, y⟫_ℝ • w) :
    PositiveCurve I (incl ∘ g) :=
  ⟨interval, op, h0, incl.contDiff.comp_contDiffOn reg, incl.contDiff.comp_contDiffOn smooth,
    rapid.map incl, rank⟩

/-- Each column is in the rank-one range, even if one column vanishes. -/
theorem Gram.in_line [CompleteSpace H] (h : Gram I G a b) {t : ℝ} (ht : t ∈ I)
    {w : H} (hw : ∀ y, G t y = ⟪w, y⟫_ℝ • w) : ∃ c : ℝ, c • w = a t := by
  apply Submodule.mem_span_singleton.mp
  rw [← Submodule.orthogonal_orthogonal (Submodule.span ℝ {w})]
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro y hy
  have zero := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy
  have e := congrArg (fun z ↦ ⟪z, y⟫_ℝ) ((h t ht y).symm.trans (hw y))
  simp only [zero, zero_smul, inner_zero_left, inner_add_left, real_inner_smul_left] at e
  exact sq_eq_zero_iff.mp (by nlinarith only [e, sq_nonneg ⟪b t, y⟫_ℝ])

end Submersion.Factorization
