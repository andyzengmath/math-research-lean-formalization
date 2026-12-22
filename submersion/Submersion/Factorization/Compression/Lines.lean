module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Connected.LocallyConnected

/-!
# Continuous unit directions for line fields on an interval

The representative vector defining the line may jump or become
unbounded. Continuity is only required of the local unit sections.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Compression

open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f u v : ℝ → H} {I U V : Set ℝ}

structure Direction (f : ℝ → H) (U : Set ℝ) (u : ℝ → H) : Prop where
  op : IsOpen U
  interval : U.OrdConnected
  cont : ContinuousOn u U
  unit : ∀ t ∈ U, ‖u t‖ = 1
  span : ∀ t ∈ U, ∃ r : ℝ, r ≠ 0 ∧ f t = r • u t

namespace Direction

theorem neg (a : Direction f U u) : Direction f U (-u) where
  op := a.op
  interval := a.interval
  cont := a.cont.neg
  unit x hx := by simpa using a.unit x hx
  span x hx := by
    obtain ⟨r, n, e⟩ := a.span x hx
    exact ⟨-r, neg_ne_zero.mpr n, by simpa using e⟩

theorem sign (a : Direction f U u) (b : Direction f V v) {x} (hx : x ∈ U ∩ V) :
    u x = v x ∨ u x = -v x := by
  obtain ⟨r, nr, er⟩ := a.span x hx.1
  obtain ⟨s, _, es⟩ := b.span x hx.2
  have same := er.symm.trans es
  have eq := congrArg norm same
  rw [norm_smul, norm_smul, a.unit _ hx.1, b.unit _ hx.2, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs] at eq
  rcases abs_eq_abs.mp eq with e | e
  · rw [← e] at same
    exact Or.inl ((smul_right_inj nr).mp same)
  right
  rw [← neg_eq_iff_eq_neg.mpr e, neg_smul, ← smul_neg] at same
  exact (smul_right_inj nr).mp same

theorem agree (a : Direction f U u) (b : Direction f V v)
    {x} (hx : x ∈ U ∩ V) (e : u x = v x) : EqOn v u (U ∩ V) := by
  have c : ContinuousOn (fun t ↦ ⟪u t, v t⟫_ℝ) (U ∩ V) :=
    (a.cont.mono inter_subset_left).inner (b.cont.mono inter_subset_right)
  intro y hy
  rcases a.sign b hy with h | h
  · exact h.symm
  have inside : (0:ℝ) ∈ Icc ⟪u y, v y⟫_ℝ ⟪u x, v x⟫_ℝ :=
    ⟨by rw [h, inner_neg_left]; exact neg_nonpos.mpr real_inner_self_nonneg,
      by rw [e]; exact real_inner_self_nonneg⟩
  obtain ⟨z,hz,zero⟩ := (a.interval.inter b.interval).isPreconnected.intermediate_value
    hy hx c inside
  change ⟪u z, v z⟫_ℝ = 0 at zero
  rcases a.sign b hz with p | p <;>
    simp [p, b.unit _ hz.2] at zero

theorem align (a : Direction f U u) (b : Direction f V v) {x} (hx : x ∈ U ∩ V) :
    ∃ w, Direction f V w ∧ EqOn w u (U ∩ V) := by
  rcases a.sign b hx with e | e
  · exact ⟨_, b, a.agree b hx e⟩
  exact ⟨_, b.neg, a.agree b.neg hx e⟩

theorem glue (a : Direction f U u) (b : Direction f V v) {x} (hx : x ∈ U ∩ V) :
    ∃ w, Direction f (U ∪ V) w := by
  classical
  obtain ⟨v, d, same⟩ := a.align b hx
  let w (y : ℝ) := if y ∈ U then u y else v y
  have l : EqOn w u U := fun _ h ↦ ite_eq_left h
  have r : EqOn w v V := by
    intro y hy
    by_cases h : y ∈ U
    · exact (l h).trans (same ⟨h,hy⟩).symm
    exact ite_eq_right h
  refine ⟨w, a.op.union d.op,
    (a.interval.isPreconnected.union x hx.1 hx.2 d.interval.isPreconnected).ordConnected,
    (a.cont.congr l).union_of_isOpen (d.cont.congr r) a.op d.op, ?_, ?_⟩
  · rintro t (h | h)
    · rw [l h, a.unit _ h]
    · rw [r h, d.unit _ h]
  rintro t (h | h)
  · rw [l h]; exact a.span t h
  rw [r h]; exact d.span t h

end Direction

end Submersion.Factorization.Compression
